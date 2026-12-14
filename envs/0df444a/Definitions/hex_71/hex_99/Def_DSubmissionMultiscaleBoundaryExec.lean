-- Prove2me | Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
-- name    : DSubmissionMultiscaleBoundaryExec
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:30:19.274592+00:00
-- url     : https://prove2.me/theorems/71997761-2a80-5677-9810-1c742a9f910c
-- title:
--   D module Submission.Multiscale.BoundaryExec
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b3.hex_c3.Def_DSubmissionMultiscalePlanBoundary2
import Definitions.hex_bd.hex_5c.Def_DSubmissionMultiscaleChargedValue3
import Definitions.hex_a4.hex_3c.Def_DSubmissionMultiscaleFreeRects3
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_53.hex_67.Def_DSubmissionAdaptiveNativeAdaptiveLabelFrames
import Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Execution and cost of one multiscale grade boundary (specification)

This file states the run/cost side of `Multiscale.BoundaryRAM.execute` on the
concrete plan `S.boundaryPlan B m f t src dst hL`. The stage proofs live in BoundaryExecTrees/Free/Charged and BoundaryOK:
the statements are a spec, split by stage so the proofs can be done in parallel.

* `boundaryCallbacks` is the multiset of child widths that one run calls, on any
  rectangular input. Every multiplicity is a function of the plan tables only, not
  of the data: per tree node and row the bundle makes `childCount flags f` calls;
  per free rectangle each endpoint makes `2^ell * R * count` calls; per charged
  group and query `j` the bundles make `|matched rows of j| * 2^(f*(2*(m-1)))` calls.
  The two chirp phases have no bundle axes and make no calls.
* `boundaryWork` is the ordinary (non-callback) work, a closed expression in the
  plan sizes.
* `boundaryCap` is a sufficient word cap, a sum of plan sizes.
* `boundary_ok` is the composite: OK with `boundaryWork + price p boundaryCallbacks`,
  plus the facts that `boundary_rows` (BoundaryValue.lean) and the free-side value
  proofs take as hypotheses.

Stage lemmas (proved in `BoundaryExec{Trees,Free,Charged}.lean`): `root_ok`, `ingress_level_ok`, `ingress_ok`,
`free_ok`, `egress_level_ok`, `egress_fold_ok`, `egress_ok`, `final_ok`, `charged_ok`.
Callback-list bookkeeping: `freeCallbacks_eq`, `chargedCallbacks_eq`, `price_callbacks`.
Derived callback-width facts for the value proofs: `tree_call_widths`,
`tree_widths_all`, `free_call_widths`, `charged_call_width`. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount)
noncomputable section

/-! ## Plan-wide facts taken as hypotheses -/

/-- The plan-wide numeric facts of one boundary. Adjacency of `src`, `dst` is not
needed by the execution side. -/
structure BoundarySetup (S : Shape) (m f t src dst : ℕ) : Prop where
  f_pos : 0 < f
  m_pos : 0 < m
  half : 2 * t = m + 1
  src_le : src ≤ 2 * t
  dst_le : dst ≤ 2 * t

theorem vol_comm (S : Shape) (m f : ℕ) :
    2 ^ (2 * (m + S.auxDim) * f) = 2 ^ (f * (2 * (m + S.auxDim))) := by
  rw [Nat.mul_comm (2 * (m + S.auxDim)) f]

variable {S : Shape} (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-! ## Callback widths -/

/-- The calls of one tree level with `R` grade rows: per node `e` and row, the
bundle on the node's flags makes `childCount` calls of width `f * |axes|`. -/
def treeCallbacks (f R : ℕ) (D : Tape TreeBundleRAM.Descriptor.T) : List ℕ :=
  (List.range D.len).flatMap fun e =>
    List.replicate (R * LinearBundleRAM.childCount (TreeBundleRAM.flagsAt D e) f)
      (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card)

/-- Ingress tree calls, in plan order. -/
def ingressCallbacks : List ℕ :=
  (List.range S.d).flatMap fun i => treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i)

/-- Egress tree calls, in plan order (plan level `i` is tree level `d - 1 - i`). -/
def egressCallbacks : List ℕ :=
  (List.range S.d).flatMap fun i =>
    treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i))

/-- Free rectangle calls: per key, the source endpoint on `2^ell` labels and
`Rs` rows, the destination endpoint on `2^ell` labels and `Rd` rows. -/
def freeCallbacks : List ℕ :=
  (S.keyList B).flatMap fun σ =>
    List.replicate (2 ^ S.ell σ * (2 * t).choose src *
        FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f) (f * (2 * S.hsOf σ)) ++
      List.replicate (2 ^ S.ell σ * (2 * t).choose dst *
        FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f) (f * (2 * S.hdOf σ))

/-- Charged calls: per group and real query `j < m`, one call per matched row
and spectator fiber, each of width `f * (2 * (auxDim + 1))`. Independent of the
group except through the group count. -/
def chargedCallbacks : List ℕ :=
  (S.chargedGroups).flatMap fun _ =>
    (List.range m).flatMap fun j =>
      List.replicate ((ChargedRectangleQueriesRAM.matched (rankTape t j src dst)).card *
          2 ^ (f * (2 * (m - 1))))
        (f * (2 * (S.auxDim + 1)))

/-- Sentinel contracts: one call's worth of every width the value proofs quote
unconditionally (width 0, the charged width, and both endpoint widths of every key).
They are never executed, so they only add a negligible term to the charge. -/
def sentinelCallbacks : List ℕ :=
  0 :: f * (2 * (S.auxDim + 1)) :: (S.keyList B).flatMap fun σ => [f * (2 * S.hsOf σ), f * (2 * S.hdOf σ)]

/-- All calls of one boundary run. -/
def boundaryCallbacks : List ℕ :=
  ingressCallbacks B m f t src ++ freeCallbacks B m f t src dst ++
    egressCallbacks B m f t dst ++ chargedCallbacks (S := S) m f t src dst ++ sentinelCallbacks B f

/-! ## List bookkeeping -/

theorem price_append' (p : ℕ → ℕ) (x y : List ℕ) :
    price p (x ++ y) = price p x + price p y := by simp [price]

theorem price_flatMap_range' (p : ℕ → ℕ) (g : ℕ → List ℕ) (n : ℕ) :
    price p ((List.range n).flatMap g) = ∑ j ∈ range n, price p (g j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, price_append', ih, sum_range_succ]; simp [price]

theorem flatMap_congr' {α β : Type*} (l : List α) (F G : α → List β)
    (hFG : ∀ x ∈ l, F x = G x) : l.flatMap F = l.flatMap G := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [hFG a (by simp), ih (fun x hx => hFG x (by simp [hx]))]

theorem flatMap_range_getD {α β : Type*} (L : List α) (d : α) (g : α → List β)
    (G : ℕ → List β) (hG : ∀ k < L.length, G k = g (L.getD k d)) :
    (List.range L.length).flatMap G = L.flatMap g := by
  induction L generalizing G with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons, hG 0 (by simp)]
    congr 1
    exact ih _ (fun k hk => by simpa using hG (k + 1) (by simp; omega))

/-- The free callbacks are exactly the leader's invoice of the free prepared plan. -/
theorem freeCallbacks_eq :
    PreparedRectangleInvoice.boundaryWidths f (S.freePrepared B m f t src dst) =
      freeCallbacks B m f t src dst := by
  unfold PreparedRectangleInvoice.boundaryWidths freePrepared freeCallbacks
  apply flatMap_range_getD _ ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩
  intro k hk
  simp only [Tape.look_tab, hk, PreparedRectangleInvoice.pieceWidths, one_ne_zero, ↓reduceIte,
    PreparedRectangleInvoice.Free.widths, PreparedRectangleInvoice.Free.endpointWidths, freePlan,
    FreeRectangleBoundaryRAM.plan, FreeRectangleEndpointsRAM.config]
  rfl

/-- The charged callbacks are exactly the leader's invoice of the charged prepared plan. -/
theorem chargedCallbacks_eq (hS : BoundarySetup S m f t src dst) :
    PreparedRectangleInvoice.boundaryWidths f (S.chargedPrepared m f t src dst hL) =
      chargedCallbacks (S := S) m f t src dst := by
  unfold PreparedRectangleInvoice.boundaryWidths chargedPrepared chargedCallbacks
  apply flatMap_range_getD _ (∅, fun _ => 0)
  intro k hk
  simp only [Tape.look_tab, hk, PreparedRectangleInvoice.pieceWidths, ↓reduceIte,
    PreparedRectangleInvoice.Charged.widths]
  apply flatMap_congr'
  intro j hj
  have hj' : j < m := List.mem_range.mp hj
  have hq := atQuery_plan (f := f) hL t src dst ((S.chargedGroups).getD k (∅, fun _ => 0)) ⟨j, hj'⟩
  simp only at hq
  rw [hq]
  have hax := axes_active (S := S) (⟨j, hj'⟩ : Fin m)
  have hlen : (activeFlags (S := S) (⟨j, hj'⟩ : Fin m)).len = 2 * (m + S.auxDim) := rfl
  have hw : f * (2 * (S.auxDim + 1)) ≠ 0 := Nat.mul_ne_zero hS.f_pos.ne' (by omega)
  simp only [PreparedRectangleInvoice.Charged.queryWidths, RectangleCallbackLedgerRAM.Charged.visits,
    RectangleCallbackLedgerRAM.Charged.width, cq, LinearBundleRAM.childCount, hax, hlen, hw, ↓reduceIte]
  rw [show 2 * (m + S.auxDim) - 2 * (S.auxDim + 1) = 2 * (m - 1) by omega]

theorem price_callbacks (p : ℕ → ℕ) :
    price p (boundaryCallbacks B m f t src dst) =
      (∑ i ∈ range S.d, price p (treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i))) +
      price p (freeCallbacks B m f t src dst) +
      (∑ i ∈ range S.d,
        price p (treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i)))) +
      price p (chargedCallbacks (S := S) m f t src dst) + price p (sentinelCallbacks B f) := by
  unfold boundaryCallbacks ingressCallbacks egressCallbacks
  simp only [price_append', price_flatMap_range']

/-! ## Ordinary work -/

/-- A chirp phase on `2^labelBits` labels with `R` rows. -/
def chirpWork (R : ℕ) : ℕ :=
  2 ^ S.labelBits * (R * FreeRectangleEndpointsRAM.rowWork (2 ^ (f * (2 * (m + S.auxDim))))
    (m + S.auxDim) + 68) + 12

/-- A tree level with `N` nodes and `R` rows (flag length `2H`). -/
def treeWork (N R : ℕ) : ℕ :=
  TreeBundleRAM.cellWork * (N + 1) * (R + 1) *
    (2 ^ (f * (2 * (m + S.auxDim))) + 2 * (m + S.auxDim) + 1)

/-- The fold of egress plan level `i` (tree level `d - 1 - i`) into its parents. -/
def foldWork (i : ℕ) : ℕ :=
  350 * ((2 * t).choose dst + 1) * (2 ^ (f * (2 * (m + S.auxDim))) + 1) *
    ((S.level B (dstOK S B) (S.d - 1 - i)).length + incidenceCount (S.egressFold B (S.d - 1 - i)) + 1)

/-- The free prepared plan on the ingress leaves, without callbacks. -/
def freeWork : ℕ :=
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  let Rs := (2 * t).choose src
  let Rd := (2 * t).choose dst
  36 * ((S.keyList B).length + 1) + 96 * ((S.level B (srcOK S B) S.d).length + 1) * (0 + 1) +
    12 * (V + 1) +
    350 * (Rd + 1) * (V + 1) *
      ((S.level B (dstOK S B) S.d).length + incidenceCount (S.freeDirectory B) + 1) + 60 +
    ((S.keyList B).map fun σ =>
      FreeRectangleBoundaryRAM.ordinary (m + S.auxDim) V (S.ell σ) (2 ^ S.ell σ) (2 ^ S.ell σ)
        Rs Rd m (2 ^ S.ell σ) + 18).sum

/-- One charged group with `M` members (`m` queries), without callbacks. This is
`ChargedRectangleBoundaryRAM.localWork M Rd V Q + 18` written out. -/
def chargedGroupWork (M : ℕ) : ℕ :=
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  let Rd := (2 * t).choose dst
  30 * (m + 1) + 600 * (M + 1) * (Rd + 1) * (V + 1) * (m + 1) + 120 +
    m * (440 * (Rd + 1) * (V + 1) * (M + 1) + 1500 * (Rd + 1) * (V + 1) + 40) + 18

/-- The charged prepared plan on the source bank, without callbacks. -/
def chargedWork : ℕ :=
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  let Rd := (2 * t).choose dst
  let W := 2 ^ S.labelBits
  36 * ((S.chargedGroups).length + 1) + 96 * (W + 1) * (Rd + 1) + 12 * (V + 1) +
    350 * (Rd + 1) * (V + 1) * (W + incidenceCount (S.chargedDirectory) + 1) + 60 +
    ((S.chargedGroups).map fun g => chargedGroupWork (S := S) m f t dst (S.members g).length).sum

/-- The ordinary work of one boundary run: `execute_ok`'s bill with the stage bills
inserted, callbacks removed. -/
def boundaryWork : ℕ :=
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  let Rs := (2 * t).choose src
  let Rd := (2 * t).choose dst
  chirpWork (S := S) m f Rs + freeWork B m f t src dst + chirpWork (S := S) m f Rd +
    chargedWork (S := S) m f t dst +
    (∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length Rs + 41)) +
    (∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length Rd +
      foldWork B m f t dst i + 110)) +
    150 * (2 ^ S.labelBits + 1) * (Rd + 1) * (V + 1) + 200

/-! ## Cap -/

/-- A sufficient word cap: a sum of plan sizes. The largest terms are the free
rectangles' local banks `2^ell * V`. -/
def boundaryCap : ℕ :=
  let V := 2 ^ (f * (2 * (m + S.auxDim)))
  2 ^ S.labelBits + (2 * t).choose src + (2 * t).choose dst + V + 2 * (m + S.auxDim) + S.d + m +
    (∑ i ∈ range (S.d + 1),
      ((S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length)) +
    (S.keyList B).length + incidenceCount (S.freeDirectory B) +
    (∑ i ∈ range S.d, incidenceCount (S.egressFold B i)) +
    (S.chargedGroups).length + incidenceCount (S.chargedDirectory) +
    ((S.keyList B).map fun σ => 2 ^ S.ell σ + 3 * (2 ^ S.ell σ * V) + S.ell σ).sum +
    ((S.chargedGroups).map fun g => (S.members g).length).sum + 16

/-! ## Callback-width facts for the value proofs -/

/-- Guarded tree widths: every tree node that makes a call has its width covered.
Nodes with no flagged axis make no call (`childCount = 0`), so no fact about
width `0` follows from the callbacks. -/
def TreeCallWidths (p : ℕ → ℕ) (cap : ℕ) : Prop :=
  (∀ n < S.d, ∀ e < (S.level B (srcOK S B) (n+1)).length,
    let u := f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.ingressLevel B m n) e)).card
    0 < u → AtWidth h u (p u) cap) ∧
  (∀ n < S.d, ∀ e < (S.level B (dstOK S B) (n+1)).length,
    let u := f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.egressLevel B m n) e)).card
    0 < u → AtWidth h u (p u) cap)

/-- Same body as `FreeSides.TreeWidths` (unguarded), restated here so this file
does not import FreeSides. -/
def TreeWidthsAll (price : ℕ → ℕ → ℕ) (cap : ℕ) : Prop :=
  (∀ n < S.d, ∀ e < (S.level B (srcOK S B) (n+1)).length, RectangleCallbackLedgerRAM.AtWidth h
    (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.ingressLevel B m n) e)).card) (price n e) cap) ∧
  (∀ n < S.d, ∀ e < (S.level B (dstOK S B) (n+1)).length, RectangleCallbackLedgerRAM.AtWidth h
    (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.egressLevel B m n) e)).card) (price (S.d + n) e) cap)

theorem tree_call_widths (hS : BoundarySetup S m f t src dst) (p : ℕ → ℕ) (cap : ℕ)
    (hcall : ∀ u ∈ boundaryCallbacks B m f t src dst, AtWidth h u (p u) cap) :
    TreeCallWidths B m f h p cap := by
  have hmem : ∀ (R : ℕ) (D : Tape TreeBundleRAM.Descriptor.T) (e : ℕ), 0 < R → e < D.len →
      0 < f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card →
      f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card ∈ treeCallbacks f R D := by
    intro R D e hR he hu
    unfold treeCallbacks
    refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr he, List.mem_replicate.mpr ⟨?_, rfl⟩⟩
    unfold LinearBundleRAM.childCount
    simp only [hu.ne', ↓reduceIte]
    exact Nat.mul_ne_zero hR.ne' (by positivity)
  constructor
  · intro n hn e he u hu
    apply hcall
    have hi : u ∈ ingressCallbacks B m f t src :=
      List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hn,
        hmem _ _ e (Nat.choose_pos hS.src_le) he hu⟩
    unfold boundaryCallbacks
    simp [hi]
  · intro n hn e he u hu
    apply hcall
    have hi : u ∈ egressCallbacks B m f t dst := by
      refine List.mem_flatMap.mpr ⟨S.d - 1 - n, List.mem_range.mpr (by omega), ?_⟩
      rw [show S.d - 1 - (S.d - 1 - n) = n by omega]
      exact hmem _ _ e (Nat.choose_pos hS.dst_le) he hu
    unfold boundaryCallbacks
    simp [hi]

theorem sentinel_mem {u : ℕ} (hu : u ∈ sentinelCallbacks B f) :
    u ∈ boundaryCallbacks B m f t src dst := by
  unfold boundaryCallbacks
  simp [hu]

/-- The unguarded form needs the width-0 contract separately. -/
theorem tree_widths_all (hS : BoundarySetup S m f t src dst) (p : ℕ → ℕ) (cap : ℕ)
    (hcall : ∀ u ∈ boundaryCallbacks B m f t src dst, AtWidth h u (p u) cap) :
    TreeWidthsAll B m f h
      (fun n e => p (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt
        (if n < S.d then S.ingressLevel B m n else S.egressLevel B m (n - S.d)) e)).card)) cap := by
  have hT := tree_call_widths B m f t src dst h hS p cap hcall
  have h0 : AtWidth h 0 (p 0) cap :=
    hcall 0 (sentinel_mem B m f t src dst (by simp [sentinelCallbacks]))
  have key : ∀ u, (0 < u → AtWidth h u (p u) cap) → AtWidth h u (p u) cap := by
    intro u hu
    rcases Nat.eq_zero_or_pos u with h' | h'
    · subst h'; exact h0
    · exact hu h'
  constructor
  · intro n hn e he
    simp only [hn, ↓reduceIte]
    exact key _ (hT.1 n hn e he)
  · intro n hn e he
    simp only [show ¬ (S.d + n < S.d) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact key _ (hT.2 n hn e he)

/-- Guarded free widths: a key's endpoint width is covered whenever it is positive.
For `D = univ` keys (`hs = hd = 0`) and keys with `|D| = L - 1` (`hd = 0`) the
endpoint makes no call. -/
theorem free_call_widths (hS : BoundarySetup S m f t src dst) (p : ℕ → ℕ) (cap : ℕ)
    (hcall : ∀ u ∈ boundaryCallbacks B m f t src dst, AtWidth h u (p u) cap) :
    ∀ σ ∈ S.keyList B,
      AtWidth h (f * (2 * S.hsOf σ)) (p (f * (2 * S.hsOf σ))) cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) (p (f * (2 * S.hdOf σ))) cap := by
  intro σ hσ
  constructor
  · exact hcall _ (sentinel_mem B m f t src dst (by
      simp only [sentinelCallbacks, List.mem_cons, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨σ, hσ, by simp⟩)))
  · exact hcall _ (sentinel_mem B m f t src dst (by
      simp only [sentinelCallbacks, List.mem_cons, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨σ, hσ, by simp⟩)))

/-- The charged width is covered as soon as some charged call exists. -/
theorem charged_call_width (p : ℕ → ℕ) (cap : ℕ)
    (hcall : ∀ u ∈ boundaryCallbacks B m f t src dst, AtWidth h u (p u) cap) :
    AtWidth h (f * (2 * (S.auxDim + 1))) (p (f * (2 * (S.auxDim + 1)))) cap := by
  exact hcall _ (sentinel_mem B m f t src dst (by simp [sentinelCallbacks]))

end
end Multiscale.Shape


