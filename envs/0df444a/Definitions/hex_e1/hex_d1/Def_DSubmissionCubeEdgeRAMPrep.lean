-- Prove2me | Definitions.hex_e1.hex_d1.Def_DSubmissionCubeEdgeRAMPrep
-- name    : DSubmissionCubeEdgeRAMPrep
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:03:13.201365+00:00
-- url     : https://prove2.me/theorems/e1d1c6af-fcb5-5e26-b8c1-63e796eee6ee
-- title:
--   D module Submission.Cube.EdgeRAMPrep
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ea.hex_f6.Def_DSubmissionCubeEdgeRows
import Definitions.hex_cf.hex_74.Def_DSubmissionMultiscaleBoundaryExecTrees2
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_64.hex_9f.Def_DSubmissionMultiscaleTreeValue
import Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Stage RAM of one cube edge: evaluation kit, ingress and the source side `prep`

The source side of a row bank `U` (`Cube.Edge.prepV`): the root chirp and the ingress
tree of the multiscale boundary plan at `(0, 0)` (a copy of
`Multiscale.BoundaryRAM.ingressBank`, run by `ingressRun`), then one free source
endpoint phase (`FreeRectangleEndpointsRAM.phase false`) per realized key on the
ingress leaves. The stage proofs are those of `Multiscale.Shape.ingress_ok` and the
endpoint half of `Multiscale.Shape.free_piece_ok`, at `src = dst = 0`.

`prep_ok`: on the edge plan and any row-shaped `U`, `prep` is OK with value `prepV U`,
ordinary work `prepWork` and the callbacks `srcCalls` (ingress tree calls, then the
source endpoint calls of every key), priced by any tariff whose widths are honoured. -/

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

abbrev Program := Code false ChildPort

/-! ## Evaluation kit -/

def fstP {s x y : Ty} (g : Program s (p x y)) : Program s x := g.comp (.atom .fst)
def sndP {s x y : Ty} (g : Program s (p x y)) : Program s y := g.comp (.atom .snd)
def lenP {s t : Ty} (g : Program s (a t)) : Program s w := g.comp (.atom .len)
def getP {s t : Ty} (g : Program s (a t)) (i : Program s w) : Program s t := (g.fork i).comp (.atom .look)

section Eval
variable {h : Handler ChildPort}

theorem comp_ok {s t u : Ty} {f : Program s t} {g : Program t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k + l + 1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem fork_ok {s t u : Ty} {f : Program s t} {g : Program s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y, z) (k + (l + 1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem fst_ok {s x y : Ty} {g : Program s (p x y)} {i : s.T} {v : (p x y).T} {k cap : ℕ}
    (hg : (g.run h i).OK v k cap) : ((fstP g).run h i).OK v.1 (k + 2) cap :=
  comp_ok (g := .atom .fst) hg (Bill.one_ok _ _)

theorem snd_ok {s x y : Ty} {g : Program s (p x y)} {i : s.T} {v : (p x y).T} {k cap : ℕ}
    (hg : (g.run h i).OK v k cap) : ((sndP g).run h i).OK v.2 (k + 2) cap :=
  comp_ok (g := .atom .snd) hg (Bill.one_ok _ _)

theorem atom_ok {s t : Ty} (o : Atom false s t) (x : s.T) (cap : ℕ) (hw : (o.run x).work = 1)
    (hp : (o.run x).peak = 0) (hv : (o.run x).valid) :
    (((.atom o : Program s t)).run h x).OK (o.run x).val 1 cap :=
  ⟨rfl, hw.le, by simp [Code.run, hp], hv⟩

theorem afst_ok {s t : Ty} (x : (p s t).T) (cap : ℕ) :
    ((Code.atom .fst : Program (p s t) s).run h x).OK x.1 1 cap := Bill.one_ok _ _

theorem asnd_ok {s t : Ty} (x : (p s t).T) (cap : ℕ) :
    ((Code.atom .snd : Program (p s t) t).run h x).OK x.2 1 cap := Bill.one_ok _ _

theorem aid_ok {s : Ty} (x : s.T) (cap : ℕ) :
    ((Code.atom .id : Program s s).run h x).OK x 1 cap := Bill.one_ok _ _

theorem acone_ok {s : Ty} (x : s.T) (cap : ℕ) :
    ((Code.atom .cone : Program s sc).run h x).OK (1 : ℂ) 1 cap := Bill.one_ok _ _

theorem len_ok {s t : Ty} {g : Program s (a t)} {i : s.T} {T : Tape t.T} {k cap : ℕ}
    (hg : (g.run h i).OK T k cap) (hT : T.len ≤ cap) : ((lenP g).run h i).OK T.len (k + 2) cap :=
  comp_ok (g := .atom .len) hg (Bill.word_ok hT)

theorem get_ok {s t : Ty} {g : Program s (a t)} {ix : Program s w} {i : s.T} {T : Tape t.T}
    {n k l cap : ℕ} (hg : (g.run h i).OK T k cap) (hi : (ix.run h i).OK n l cap) :
    ((getP g ix).run h i).OK (T.look n t.blank) (k + (l + 1) + 2) cap :=
  comp_ok (g := .atom .look) (fork_ok hg hi) (Bill.one_ok _ _)

theorem up_ok {s u t : Ty} {g : Program s t} {x : (p s u).T} {v : t.T} {k cap : ℕ}
    (hg : (g.run h x.1).OK v k cap) : ((Code.comp (.atom .fst) g : Program (p s u) t).run h x).OK v
      (1 + k + 1) cap :=
  comp_ok (afst_ok x cap) hg

theorem import_ok {s t : Ty} {f : Prog false s t} {x : s.T} {y : t.T} {k cap : ℕ}
    (hf : (run f x).OK y k cap) : ((Code.importClosed f : Program s t).run h x).OK y (k + 1) cap :=
  hf.pay (Nat.zero_le cap)

theorem tab_ok' {s t : Ty} {n : Program s w} {body : Program (p s w) t} {x : s.T} {N kn cap : ℕ}
    {v : ℕ → t.T} (W : ℕ → ℕ) (hn : (n.run h x).OK N kn cap) (hN : N ≤ cap)
    (hb : ∀ i < N, (body.run h (x, i)).OK (v i) (W i) cap) :
    ((Code.tab n body).run h x).OK (Tape.tab N v)
      (kn + (1 + ∑ i ∈ range N, (W i + 3) + (1 + N)) + 1) cap :=
  (hn.pass (f := fun l => Bill.tab l t.blank (fun i => body.run h (x, i)))
    (Bill.tab_ok W N cap t.blank hN hb)).pay (Nat.zero_le cap)

theorem loop_ok' {s t : Ty} {n : Program s w} {init : Program s t}
    {body : Program (p s (p w t)) t} {x : s.T} {v : ℕ → t.T} {N kn ki cap : ℕ} (W : ℕ → ℕ)
    (hn : (n.run h x).OK N kn cap) (hi : (init.run h x).OK (v 0) ki cap) (hN : N ≤ cap)
    (hb : ∀ i < N, (body.run h (x, (i, v i))).OK (v (i + 1)) (W i) cap) :
    ((Code.loop n init body).run h x).OK (v N)
      (kn + (ki + (1 + ∑ i ∈ range N, (W i + 1))) + 1) cap :=
  (hn.pass (f := fun l => (init.run h x).pass (fun y =>
      Bill.steps y (fun i z => body.run h (x, (i, z))) l))
    (hi.pass (f := fun y => Bill.steps y (fun i z => body.run h (x, (i, z))) N)
      (Bill.native_steps_ok W N cap hN hb))).pay (Nat.zero_le cap)

end Eval

/-! ## List and price bookkeeping -/

theorem price_append (pr : ℕ → ℕ) (x y : List ℕ) : price pr (x ++ y) = price pr x + price pr y := by
  simp [price]

theorem price_replicate (pr : ℕ → ℕ) (n u : ℕ) : price pr (List.replicate n u) = n * pr u := by
  simp [price, List.map_replicate, List.sum_replicate]

theorem price_flatMap {α : Type*} (pr : ℕ → ℕ) (L : List α) (g : α → List ℕ) :
    price pr (L.flatMap g) = (L.map fun a => price pr (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [price]

theorem price_flatMap_range (pr : ℕ → ℕ) (n : ℕ) (g : ℕ → List ℕ) :
    price pr ((List.range n).flatMap g) = ∑ e ∈ range n, price pr (g e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, price_append, ih, Finset.sum_range_succ]
    simp [price]

theorem le_price {pr : ℕ → ℕ} {u : ℕ} {L : List ℕ} (hu : u ∈ L) : pr u ≤ price pr L :=
  List.le_sum_of_mem (List.mem_map_of_mem hu)

theorem atWidth_mono {h : Handler ChildPort} {u r r' cap : ℕ} (hw : AtWidth h u r cap) (hr : r ≤ r') :
    AtWidth h u r' cap := fun x => (hw x).mono hr le_rfl

/-! ## The boundary plan at `(0, 0)` -/

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-- Rows, coordinates. -/
abbrev Vol (S : Shape) (m f : ℕ) : ℕ := 2 ^ (f * (2 * (m + S.auxDim)))

theorem setup0 (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m) : BoundarySetup S m f t 0 0 :=
  ⟨hf, hm0, hm, Nat.zero_le _, Nat.zero_le _⟩

theorem keyAt_mem (k : ℕ) (hk : k < Edge.nKeys B) : Edge.keyAt B k ∈ S.keyList B := by
  unfold Edge.keyAt
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem sum_keys {β : Type*} [AddCommMonoid β] (g : S.Key → β) :
    ∑ k ∈ range (Edge.nKeys B), g (Edge.keyAt B k) = ((S.keyList B).map g).sum :=
  Multiscale.Shape.sum_range_getD__gc38a73 (S.keyList B) _ g

/-- The key-wise part of the boundary cap. -/
theorem key_cap0 (σ : S.Key) (hσ : σ ∈ S.keyList B) (cap : ℕ)
    (hcap : boundaryCap B m f t 0 0 ≤ cap) :
    2 ^ S.ell σ + 3 * (2 ^ S.ell σ * Vol S m f) + S.ell σ + (2 * t).choose 0 +
      Vol S m f + 2 * (m + S.auxDim) + m + (S.keyList B).length + 16 ≤ cap := by
  have hle : 2 ^ S.ell σ + 3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ ≤
      ((S.keyList B).map fun σ =>
        2 ^ S.ell σ + 3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hσ)
  unfold boundaryCap at hcap
  dsimp only at hcap
  unfold Vol
  have := Nat.two_pow_pos S.labelBits
  have := Nat.two_pow_pos (f * (2 * (m + S.auxDim)))
  omega

/-! ## The ingress program (a copy of `BoundaryRAM.ingressBank`) -/

/-- The ingress part of a boundary plan. -/
def ingr : Program BoundaryRAM.Input BoundaryRAM.Ingress := fstP (fstP (.atom .fst))

/-- Root chirp, then the ingress levels. -/
def ingressRun : Program BoundaryRAM.Input (Bank .left) :=
  .loop (lenP (sndP ingr)) (BoundaryRAM.phaseOn (fstP ingr) (.atom .snd))
    (BoundaryRAM.levelOn (getP (sndP (.comp (.atom .fst) ingr)) (fstP (.atom .snd))) (sndP (.atom .snd)))

/-- The generic ingress loop, from the stage bills (as in `BoundaryRAM.execute_ok`). -/
theorem ingressRun_ok (plan : BoundaryRAM.Plan.T) (U : Data) (cap : ℕ) (wRoot : ℕ) (wLevel : ℕ → ℕ)
    (hn : plan.1.1.2.len ≤ cap)
    (hRoot : (BoundaryRAM.phaseBill h plan.1.1.1 U).OK (BoundaryRAM.ingressAt h plan U 0) wRoot cap)
    (hLevel : ∀ i < plan.1.1.2.len,
      (BoundaryRAM.levelBill h (plan.1.1.2.look i BoundaryRAM.Level.blank) (BoundaryRAM.ingressAt h plan U i)).OK
        (BoundaryRAM.ingressAt h plan U (i + 1)) (wLevel i) cap) :
    (ingressRun.run h (plan, U)).OK (BoundaryRAM.leaves h plan U)
      (wRoot + ∑ i ∈ range plan.1.1.2.len, (wLevel i + 41) + 40) cap := by
  let x : BoundaryRAM.Input.T := (plan, U)
  have hIng : ((ingr : Program BoundaryRAM.Input BoundaryRAM.Ingress).run h x).OK plan.1.1 5 cap :=
    fst_ok (fst_ok (afst_ok x cap))
  have hn' := len_ok (snd_ok hIng) hn
  have hinit := BoundaryRAM.phaseOn_ok h (fst_ok hIng) (asnd_ok x cap) hRoot
  have hI := loop_ok' (h := h) (x := x) (v := BoundaryRAM.ingressAt h plan U)
    (body := BoundaryRAM.levelOn (getP (sndP (.comp (.atom .fst) ingr)) (fstP (.atom .snd)))
      (sndP (.atom .snd)))
    (fun i => wLevel i + 40) hn' hinit hn (by
      intro i hi
      let y : (p BoundaryRAM.Input (p w (Bank .left))).T := (x, (i, BoundaryRAM.ingressAt h plan U i))
      have hlv := get_ok (snd_ok (up_ok (x := y) hIng))
        (fst_ok (asnd_ok (h := h) (s := BoundaryRAM.Input) (t := p w (Bank .left)) y cap))
      have hz := snd_ok (asnd_ok (h := h) (s := BoundaryRAM.Input) (t := p w (Bank .left)) y cap)
      exact (BoundaryRAM.levelOn_ok h hlv hz (hLevel i hi)).mono (by omega) le_rfl)
  unfold ingressRun
  refine hI.mono ?_ le_rfl
  have e1 : ∑ i ∈ range plan.1.1.2.len, (wLevel i + 40 + 1) =
      ∑ i ∈ range plan.1.1.2.len, (wLevel i + 41) := rfl
  rw [e1]
  generalize ∑ i ∈ range plan.1.1.2.len, (wLevel i + 41) = A
  omega

/-- Ordinary work of the ingress at `(0, 0)`. -/
def ingressWork : ℕ :=
  chirpWork (S := S) m f ((2 * t).choose 0) +
    ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length ((2 * t).choose 0) + 41) + 40

/-- The ingress at `(0, 0)`: the leaves, their shape and the bill. -/
theorem ingress0_ok (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) U)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ u ∈ ingressCallbacks B m f t 0, AtWidth h u (pr u) cap) :
    (ingressRun.run h (S.boundaryPlan B m f t 0 0 hL, U)).OK (Edge.leaves B m f t hL h U)
        (ingressWork B m f t + price pr (ingressCallbacks B m f t 0)) cap ∧
      Rectangular (S.level B (srcOK S B) S.d).length ((2 * t).choose 0) (Vol S m f)
        (Edge.leaves B m f t hL h U) := by
  have hS := setup0 m f t hf hm hm0 (S := S)
  have hI := ingress_ok B m f t 0 0 hL h hS U hU pr cap hcap hcall
  have hR := root_ok B m f t 0 0 hL h hS U hU cap hcap
  dsimp only at hI hR
  have hlen : (S.boundaryPlan B m f t 0 0 hL).1.1.2.len = S.d := Tape.len_tab _ _
  have hd : (S.boundaryPlan B m f t 0 0 hL).1.1.2.len ≤ cap := by
    rw [hlen]; unfold boundaryCap at hcap; dsimp only at hcap
    generalize (2 : ℕ) ^ S.labelBits = A at hcap
    generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hcap
    omega
  have hrun := ingressRun_ok h (S.boundaryPlan B m f t 0 0 hL) U cap _ _ hd hR.1 hI.2
  refine ⟨hrun.mono ?_ le_rfl, ?_⟩
  · rw [hlen]
    unfold ingressWork ingressCallbacks
    rw [price_flatMap_range]
    have e : ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length ((2 * t).choose 0) +
          price pr (treeCallbacks f ((2 * t).choose 0) (S.ingressLevel B m i)) + 41) =
        ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length ((2 * t).choose 0) + 41) +
          ∑ i ∈ range S.d, price pr (treeCallbacks f ((2 * t).choose 0) (S.ingressLevel B m i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by omega
    rw [e]
    omega
  · have := hI.1 S.d le_rfl
    unfold Edge.leaves BoundaryRAM.leaves
    rw [hlen]
    exact this

/-! ## The source side -/

/-- Context of the key loop: `((plan, U), leaves)`. -/
abbrev PrepCtx := p (p Edge.Plan (Bank .left)) (Bank .left)

/-- The rectangle slots of the free part of the boundary plan. -/
def rectsP : Program PrepCtx (a PreparedGradeBoundaryRAM.Rect) :=
  sndP (sndP (sndP (fstP (sndP (fstP (fstP (fstP (.atom .fst))))))))

/-- The source endpoint plan of key slot `k`. -/
def srcEnd : Program (p PrepCtx w) FreeRectangleBoundaryRAM.EndpointPlan :=
  fstP (sndP (sndP (getP (Code.comp (.atom .fst) rectsP) (.atom .snd))))

/-- The source endpoint phase of key slot `k` on the leaves. -/
def srcKey : Program (p PrepCtx w) (Bank .left) :=
  (Code.fork (fstP srcEnd) (Code.fork (sndP srcEnd) (sndP (.atom .fst)))).comp
    (FreeRectangleEndpointsRAM.phase false)

/-- The ingress input: the boundary plan and the row. -/
def ingressIn : Program (p Edge.Plan (Bank .left)) BoundaryRAM.Input :=
  .fork (fstP (.atom .fst)) (.atom .snd)

/-- **prep**: `(plan, U) ↦ (U, [A_σ])`. -/
def prep : Program (p Edge.Plan (Bank .left)) Edge.Cache :=
  .fork (.atom .snd)
    ((Code.fork (.atom .id) (ingressIn.comp ingressRun)).comp (.tab (lenP rectsP) srcKey))

theorem rectsP_ok (c : PrepCtx.T) (cap : ℕ) :
    (rectsP.run h c).OK c.1.1.1.1.2.1.2.2.2 17 cap :=
  snd_ok (snd_ok (snd_ok (fst_ok (snd_ok (fst_ok (fst_ok (fst_ok (afst_ok c cap))))))))

theorem srcEnd_ok (c : PrepCtx.T) (k cap : ℕ) :
    (srcEnd.run h (c, k)).OK
      ((c.1.1.1.1.2.1.2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank).2.2.1) 29 cap := by
  have hk := asnd_ok (h := h) (s := PrepCtx) (t := Ty.w) (c, k) cap
  have hr := up_ok (u := Ty.w) (x := (c, k)) (rectsP_ok h c cap)
  exact (fst_ok (snd_ok (snd_ok (get_ok hr hk)))).mono (by norm_num) le_rfl

/-- The source endpoint calls of every key (`R = 1`). -/
def srcEndCalls : List ℕ :=
  (S.keyList B).flatMap fun σ =>
    List.replicate (2 ^ S.ell σ * (2 * t).choose 0 *
      FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f) (f * (2 * S.hsOf σ))

/-- **Callbacks of `prep`**: the ingress tree, then the source endpoints. -/
def srcCalls : List ℕ := ingressCallbacks B m f t 0 ++ srcEndCalls B m f t

/-- One source endpoint phase, without callbacks. -/
def srcEndWork (σ : S.Key) : ℕ :=
  2 ^ S.ell σ * ((2 * t).choose 0 * FreeRectangleEndpointsRAM.rowWork (Vol S m f) (m + S.auxDim) + 68) + 100

/-- **Ordinary work of `prep`**. -/
def prepWork : ℕ :=
  ingressWork B m f t + ((S.keyList B).map fun σ => srcEndWork m f t σ).sum + 4 * Edge.nKeys B + 200

/-- One source endpoint phase on the leaves. -/
theorem srcKey_ok (hm0 : 0 < m) (U X : Data)
    (hX : Rectangular (S.level B (srcOK S B) S.d).length ((2 * t).choose 0) (Vol S m f) X)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ u ∈ srcEndCalls B m f t, AtWidth h u (pr u) cap) (k : ℕ) (hk : k < Edge.nKeys B) :
    (srcKey.run h (((Edge.plan B m f t hL, U), X), k)).OK
      (Edge.srcImage B m f t h (Edge.keyAt B k) X)
      (srcEndWork m f t (Edge.keyAt B k) +
        price pr (List.replicate (2 ^ S.ell (Edge.keyAt B k) * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf (Edge.keyAt B k)) f)
          (f * (2 * S.hsOf (Edge.keyAt B k))))) cap := by
  set σ := Edge.keyAt B k with hσdef
  have hσ : σ ∈ S.keyList B := keyAt_mem B k hk
  let c : PrepCtx.T := ((Edge.plan B m f t hL, U), X)
  have he := srcEnd_ok h c k cap
  have hpl : c.1.1.1.1.2.1.2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank =
      (1, ChargedRectangleBoundaryRAM.Plan.blank, S.freePlan B m f t 0 0 σ) :=
    Edge.plan_piece B m f t hL k hk
  rw [hpl] at he
  have hX' := snd_ok (afst_ok (h := h) (s := PrepCtx) (t := Ty.w) (c, k) cap)
  have hin := fork_ok (fst_ok he) (fork_ok (snd_ok he) hX')
  have hH : 0 < m + S.auxDim := by omega
  have hsB : m + S.hsOf σ ≤ m + S.auxDim := by have := hsOf_le B hσ; omega
  have hkc := key_cap0 B m f t σ hσ cap hcap
  have hDlen : (S.freePlan B m f t 0 0 σ).1.2.len = 2 ^ S.ell σ := rfl
  have hw : 0 < (S.freePlan B m f t 0 0 σ).1.2.len * (2 * t).choose 0 *
      FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f →
      AtWidth h (f * (2 * S.hsOf σ)) (pr (f * (2 * S.hsOf σ))) cap := by
    intro hpos
    apply hcall
    refine List.mem_flatMap.mpr ⟨σ, hσ, List.mem_replicate.mpr ⟨?_, rfl⟩⟩
    rw [hDlen] at hpos
    omega
  have hside := RectangleCallbackLedgerRAM.Free.side false h (m + S.auxDim) m (S.hsOf σ) f
    ((2 * t).choose 0) ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).1.2 X
    (pr (f * (2 * S.hsOf σ))) cap hH hsB hw
  have hph := FreeRectangleEndpointsRAM.phase_ok false h (m + S.auxDim) m (S.hsOf σ) f
    ((2 * t).choose 0) (S.level B (srcOK S B) S.d).length (Vol S m f) cap
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).1.2 X hH hsB rfl hX
    (by
      intro e he
      rw [hDlen] at he
      simp only [Multiscale.Shape.freePlan, FreeRectangleBoundaryRAM.plan,
        FreeRectangleEndpointsRAM.indexAt, FreeRectangleEndpointsRAM.mapAt, Tape.look_tab, he,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨leafIndex_lt B σ hσ _, (S.chartOf m f _).length⟩)
    (by
      rw [hDlen]; unfold Vol at hkc ⊢
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hkc ⊢
      generalize (2 : ℕ) ^ S.ell σ = E at hkc ⊢
      omega) hside.1
  have hrun := comp_ok hin hph
  refine hrun.mono ?_ le_rfl
  rw [price_replicate]
  have hb := hside.2
  rw [hDlen] at hb ⊢
  unfold srcEndWork
  generalize FreeRectangleEndpointsRAM.childBills false h (m + S.auxDim) m (S.hsOf σ) f ((2 * t).choose 0)
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).1.2 X = CB at hb ⊢
  generalize (2 : ℕ) ^ S.ell σ * (2 * t).choose 0 *
    FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f * pr (f * (2 * S.hsOf σ)) = PB at hb ⊢
  generalize (2 : ℕ) ^ S.ell σ * ((2 * t).choose 0 * FreeRectangleEndpointsRAM.rowWork (Vol S m f) (m + S.auxDim) + 68) = OW
  omega

theorem prep_ok (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) U)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ u ∈ srcCalls B m f t, AtWidth h u (pr u) cap) :
    (prep.run h (Edge.plan B m f t hL, U)).OK (Edge.prepV B m f t hL h U)
      (prepWork B m f t + price pr (srcCalls B m f t)) cap := by
  have hI := ingress0_ok B m f t hL h hf hm hm0 U hU pr cap hcap
    (fun u hu => hcall u (List.mem_append_left _ hu))
  let x : (p Edge.Plan (Bank .left)).T := (Edge.plan B m f t hL, U)
  have hin : (ingressIn.run h x).OK (S.boundaryPlan B m f t 0 0 hL, U) 6 cap :=
    (fork_ok (fst_ok (afst_ok x cap)) (asnd_ok x cap)).mono (by norm_num) le_rfl
  have hX := fork_ok (aid_ok (h := h) x cap) (comp_ok hin hI.1)
  let c : PrepCtx.T := (x, Edge.leaves B m f t hL h U)
  have hN : (Edge.nKeys B) ≤ cap := by
    unfold boundaryCap at hcap; dsimp only at hcap; unfold Edge.nKeys
    generalize (2 : ℕ) ^ S.labelBits = A at hcap
    generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hcap
    omega
  have hn : ((lenP rectsP).run h c).OK (Edge.nKeys B) 19 cap := len_ok (rectsP_ok h c cap) hN
  have hT := tab_ok' (h := h) (body := srcKey) (x := c)
    (v := fun k => Edge.srcImage B m f t h (Edge.keyAt B k) (Edge.leaves B m f t hL h U))
    (fun k => srcEndWork m f t (Edge.keyAt B k) +
        price pr (List.replicate (2 ^ S.ell (Edge.keyAt B k) * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf (Edge.keyAt B k)) f)
          (f * (2 * S.hsOf (Edge.keyAt B k)))))
    hn hN (fun k hk => srcKey_ok B m f t hL h hm0 U _ hI.2 pr cap hcap
      (fun u hu => hcall u (List.mem_append_right _ hu)) k hk)
  have hall := fork_ok (asnd_ok (h := h) x cap) (comp_ok hX hT)
  unfold prep
  refine hall.mono ?_ le_rfl
  rw [Finset.sum_congr rfl (fun k _ => (Nat.add_assoc _ _ 3).trans (by
      rw [Nat.add_comm (price _ _) 3, ← Nat.add_assoc])), Finset.sum_add_distrib]
  rw [sum_keys B (fun σ => srcEndWork m f t σ + 3),
    sum_keys B (fun σ => price pr (List.replicate (2 ^ S.ell σ * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f) (f * (2 * S.hsOf σ))))]
  unfold prepWork srcCalls srcEndCalls
  rw [price_append, price_flatMap]
  have e3 : ((S.keyList B).map fun σ => srcEndWork m f t σ + 3).sum =
      ((S.keyList B).map fun σ => srcEndWork m f t σ).sum + 3 * Edge.nKeys B := by
    unfold Edge.nKeys
    induction (S.keyList B) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [e3]
  generalize ((S.keyList B).map fun σ => srcEndWork m f t σ).sum = SW
  generalize ((S.keyList B).map fun σ => price pr (List.replicate (2 ^ S.ell σ * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f) (f * (2 * S.hsOf σ)))).sum = SP
  generalize ingressWork B m f t = IW
  generalize price pr (ingressCallbacks B m f t 0) = IP
  omega

end
end Cube.EdgeRAM


