-- Prove2me | Definitions.hex_cf.hex_74.Def_DSubmissionMultiscaleBoundaryExecTrees2
-- name    : DSubmissionMultiscaleBoundaryExecTrees2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:31:00.016574+00:00
-- url     : https://prove2.me/theorems/cf74954c-edce-5744-a392-282db668931c
-- title:
--   D module Submission.Multiscale.BoundaryExecTrees
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
import Definitions.hex_53.hex_67.Def_DSubmissionAdaptiveNativeAdaptiveLabelFrames
import Definitions.hex_e4.hex_f5.Def_DSubmissionAdaptiveNativeMiddleGradeTraversalRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Boundary execution: chirps, ingress and egress trees -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount)
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L) (h : Handler ChildPort)


/-! ## Helpers -/

theorem price_replicate' (p : ℕ → ℕ) (n u : ℕ) : price p (List.replicate n u) = n * p u := by
  simp [price, List.map_replicate, List.sum_replicate]

theorem price_flatMap_range (p : ℕ → ℕ) (n : ℕ) (g : ℕ → List ℕ) :
    price p ((List.range n).flatMap g) = ∑ e ∈ range n, price p (g e) := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, Finset.sum_range_succ, ← ih]
    simp [price, List.sum_append]

/-- One tree level on a rectangular bank: run, bill and shape. -/
theorem level_gen (h : Handler ChildPort) (f R W V F cap : ℕ)
    (D : Tape TreeBundleRAM.Descriptor.T) (X : Data)
    (hF : 0 < F) (hV : V = 2 ^ (f * F)) (shape : Rectangular W R V X)
    (hD : ∀ e < D.len, TreeBundleRAM.parentAt D e < W ∧ (TreeBundleRAM.flagsAt D e).len = F)
    (hcap : D.len + R + V + F + 4 ≤ cap) (p : ℕ → ℕ)
    (hcall : ∀ u ∈ treeCallbacks f R D, AtWidth h u (p u) cap) :
    (Multiscale.BoundaryRAM.levelBill h ((f, R), D) X).OK
        (Multiscale.BoundaryRAM.levelBill h ((f, R), D) X).val
        (TreeBundleRAM.cellWork * (D.len + 1) * (R + 1) * (V + F + 1) +
          price p (treeCallbacks f R D)) cap ∧
      Rectangular D.len R V (Multiscale.BoundaryRAM.levelBill h ((f, R), D) X).val := by
  have hchild : ∀ e < D.len, ∀ r < R, ∀ k < LinearBundleRAM.childCount (TreeBundleRAM.flagsAt D e) f,
      (AdaptiveAxisPassRAM.children h (ChargedRectangleBundlesRAM.childInput
        (TreeBundleRAM.flagsAt D e) f (TreeBundleRAM.dataRow D X e r)) k).valid ∧
      (AdaptiveAxisPassRAM.children h (ChargedRectangleBundlesRAM.childInput
        (TreeBundleRAM.flagsAt D e) f (TreeBundleRAM.dataRow D X e r)) k).peak ≤ cap ∧
      (AdaptiveAxisPassRAM.children h (ChargedRectangleBundlesRAM.childInput
        (TreeBundleRAM.flagsAt D e) f (TreeBundleRAM.dataRow D X e r)) k).work ≤
        p (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card) := by
    intro e he r hr k hk
    have hFl : 0 < (TreeBundleRAM.flagsAt D e).len := (hD e he).2 ▸ hF
    have hx : (AdaptiveAxisPassRAM.gathered (ChargedRectangleBundlesRAM.childInput
        (TreeBundleRAM.flagsAt D e) f (TreeBundleRAM.dataRow D X e r)) k).len =
        2 ^ (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card) :=
      (LinearBundleRAM.dimensions (TreeBundleRAM.flagsAt D e) f hFl).1
    have hmem : f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card ∈ treeCallbacks f R D := by
      unfold treeCallbacks
      exact List.mem_flatMap.2 ⟨e, List.mem_range.2 he,
        List.mem_replicate.2 ⟨Nat.mul_ne_zero (by omega) (by omega), rfl⟩⟩
    have hok := RectangleCallbackLedgerRAM.actual_child (hcall _ hmem) _ hx
    exact ⟨hok.valid, hok.bound, hok.time⟩
  have hstep := TreeBundleRAM.step_ok h f R W V F cap D X hF hV shape hD hcap
    (fun e he r hr k hk => ⟨(hchild e he r hr k hk).1, (hchild e he r hr k hk).2.1⟩)
  have hbill : TreeBundleRAM.childBills h f R D X ≤ price p (treeCallbacks f R D) := by
    rw [treeCallbacks, price_flatMap_range]
    unfold TreeBundleRAM.childBills
    apply Finset.sum_le_sum
    intro e he
    rw [price_replicate']
    have he' := Finset.mem_range.1 he
    calc _ ≤ ∑ r ∈ range R, ∑ k ∈ range (LinearBundleRAM.childCount (TreeBundleRAM.flagsAt D e) f),
          p (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card) :=
          Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun k hk =>
            (hchild e he' r (Finset.mem_range.1 hr) k (Finset.mem_range.1 hk)).2.2
      _ = _ := by simp [Finset.sum_const, Finset.card_range, mul_assoc]
  refine ⟨⟨rfl, hstep.time.trans (by omega), hstep.bound, hstep.valid⟩, ?_⟩
  have hr : (Multiscale.BoundaryRAM.levelBill h ((f, R), D) X).val = TreeBundleRAM.image h f R D X :=
    hstep.result
  rw [hr]
  exact TreeBundleRAM.image_rectangular h f R V F D X W hV shape hD

/-- A chirp phase on a full label bank: no calls, run, bill and shape. -/
theorem chirp_gen {S : Shape} (h : Handler ChildPort) (m f R : ℕ) (hH : 0 < m + S.auxDim)
    (X : Data) (hX : Rectangular (2 ^ S.labelBits) R (2 ^ (f * (2 * (m + S.auxDim)))) X) (cap : ℕ)
    (hcap : 2 ^ S.labelBits + R + 2 ^ (f * (2 * (m + S.auxDim))) + 2 * (m + S.auxDim) + 4 ≤ cap) :
    (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f R) X).OK
        (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f R) X).val (chirpWork (S := S) m f R) cap ∧
      Rectangular (2 ^ S.labelBits) R (2 ^ (f * (2 * (m + S.auxDim))))
        (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f R) X).val := by
  let H := m + S.auxDim
  let V := 2 ^ (f * (2 * H))
  let W := 2 ^ S.labelBits
  let C := S.chirpChart m f
  let D : Tape AdaptiveDFT.FreeRectangleEndpointsRAM.Descriptor.T := Tape.tab W fun l => (l, C.tape)
  have hDlen : D.len = W := Tape.len_tab ..
  have hmap : ∀ e < D.len, AdaptiveDFT.FreeRectangleEndpointsRAM.mapAt D e = C.tape := by
    intro e he
    simp only [AdaptiveDFT.FreeRectangleEndpointsRAM.mapAt, D, Tape.look_tab, if_pos (hDlen ▸ he)]
  have hs : ∀ e < D.len, AdaptiveDFT.FreeRectangleEndpointsRAM.indexAt true D e < W ∧
      (AdaptiveDFT.FreeRectangleEndpointsRAM.mapAt D e).len = V := by
    intro e he
    refine ⟨by simpa [AdaptiveDFT.FreeRectangleEndpointsRAM.indexAt, hDlen] using he, ?_⟩
    rw [hmap e he]
    exact C.length
  have hcount : AdaptiveDFT.FreeRectangleEndpointsRAM.count H m 0 f = 0 := by
    have hc : (AdaptiveDFT.LinearBundleRAM.axes (AdaptiveDFT.FreeRectangleEndpointsRAM.flags H m 0)).card = 0 :=
      AdaptiveDFT.LinearBundleAxesRAM.auxiliary_axes hH (by omega)
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.count, AdaptiveDFT.LinearBundleRAM.childCount, hc]
  have hok := AdaptiveDFT.FreeRectangleEndpointsRAM.phase_ok true h H m 0 f R W V cap 1 D X hH
    (by omega) rfl hX hs (by rw [hDlen]; omega)
    (fun e _ r _ k hk => absurd hk (by rw [hcount]; omega))
  have hzero : AdaptiveDFT.FreeRectangleEndpointsRAM.childBills true h H m 0 f R 1 D X = 0 := by
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.childBills, AdaptiveDFT.FreeRectangleEndpointsRAM.calls,
      hcount]
  have hsh := AdaptiveDFT.FreeRectangleEndpointsRAM.image_shape true h H m 0 f R W V 1 D X hX hs
  rw [hDlen] at hsh
  have hY : (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f R) X).val =
      AdaptiveDFT.FreeRectangleEndpointsRAM.image true h H m 0 f R 1 D X := hok.result
  refine ⟨⟨rfl, hok.time.trans ?_, hok.bound, hok.valid⟩, hY ▸ hsh⟩
  rw [hzero, hDlen]
  exact le_rfl

theorem level_zero_length {S : Shape} (B : S.Banks) (ok : ℕ → BState → S.Label → Bool) :
    (S.level B ok 0).length = 2 ^ S.labelBits := by
  simp [level, labels]

theorem cap_facts {cap : ℕ} (hcap : boundaryCap B m f t src dst ≤ cap) :
    2 ^ S.labelBits + (2 * t).choose src + (2 * t).choose dst + 2 ^ (f * (2 * (m + S.auxDim))) +
        2 * (m + S.auxDim) + S.d + 16 ≤ cap ∧
    (∀ i ≤ S.d, (S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length +
        (2 * t).choose src + (2 * t).choose dst + 2 ^ (f * (2 * (m + S.auxDim))) +
        2 * (m + S.auxDim) + 16 ≤ cap) ∧
    (∀ i < S.d, incidenceCount (S.egressFold B i) + (S.level B (dstOK S B) i).length +
        (2 * t).choose dst + 2 ^ (f * (2 * (m + S.auxDim))) + 16 ≤ cap) := by
  unfold boundaryCap at hcap
  dsimp only at hcap
  generalize (2:ℕ) ^ S.labelBits = A at hcap ⊢
  generalize (2:ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hcap ⊢
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
  · have hs : (S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length ≤
        ∑ i ∈ range (S.d + 1), ((S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length) :=
      Finset.single_le_sum (f := fun i => (S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  · have hs : (S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length ≤
        ∑ i ∈ range (S.d + 1), ((S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length) :=
      Finset.single_le_sum (f := fun i => (S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    have hs' : incidenceCount (S.egressFold B i) ≤ ∑ i ∈ range S.d, incidenceCount (S.egressFold B i) :=
      Finset.single_le_sum (f := fun i => incidenceCount (S.egressFold B i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    omega

theorem output_rect__mf114da (Bn V : ℕ) (D : RectangleBankAccumulationRAM.Lists)
    (Xs : RectangleBankAccumulationRAM.Pieces) (U : Data) :
    Rectangular D.len Bn V (RectangleBankAccumulationRAM.output Bn V D Xs U) := by
  refine ⟨rfl, fun l hl => ?_⟩
  simp only [RectangleBankAccumulationRAM.output, Tape.look_tab, if_pos hl, Tape.len_tab, true_and]
  intro r hr
  rw [if_pos hr]
  rfl

theorem ingress_look (i : ℕ) (hi : i < S.d) :
    (S.boundaryPlan B m f t src dst hL).1.1.2.look i Multiscale.BoundaryRAM.Level.blank =
      ((f, (2 * t).choose src), S.ingressLevel B m i) := by
  show (Tape.tab S.d fun i => ((f, (2 * t).choose src), S.ingressLevel B m i)).look i _ = _
  rw [Tape.look_tab, if_pos hi]

theorem egress_look (i : ℕ) (hi : i < S.d) :
    Multiscale.BoundaryRAM.egressLevel (S.boundaryPlan B m f t src dst hL) i =
      (((f, (2 * t).choose dst), S.egressLevel B m (S.d - 1 - i)),
        (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))), S.egressFold B (S.d - 1 - i))) := by
  show (Tape.tab S.d fun i => (((f, (2 * t).choose dst), S.egressLevel B m (S.d - 1 - i)),
    (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))), S.egressFold B (S.d - 1 - i)))).look i _ = _
  rw [Tape.look_tab, if_pos hi]

/-! ## Stage lemmas

Notation in the statements: `Rs = (2t).choose src`, `Rd = (2t).choose dst`,
`V = 2^(f*(2*(m+auxDim)))`, `Nin i = |level srcOK i|`, `Nout i = |level dstOK i|`. -/

/-- Stage 1: the root chirp. No calls. -/
theorem root_ok (hS : BoundarySetup S m f t src dst) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    (Multiscale.BoundaryRAM.phaseBill h plan.1.1.1 U).OK
        (Multiscale.BoundaryRAM.ingressAt h plan U 0) (chirpWork (S := S) m f ((2 * t).choose src)) cap ∧
      Rectangular (S.level B (srcOK S B) 0).length ((2 * t).choose src)
        (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.ingressAt h plan U 0) := by
  intro plan
  have hH : 0 < m + S.auxDim := by have := hS.m_pos; omega
  have hc := (cap_facts B m f t src dst hcap).1
  have hg := chirp_gen h m f ((2 * t).choose src) hH U hU cap (by omega)
  refine ⟨hg.1, ?_⟩
  rw [level_zero_length]
  exact hg.2

/-- Stage 2, one ingress level. -/
theorem ingress_level_ok (hS : BoundarySetup S m f t src dst) (U : Data) (p : ℕ → ℕ) (cap : ℕ)
    (hcap : boundaryCap B m f t src dst ≤ cap) (i : ℕ) (hi : i < S.d)
    (hX : Rectangular (S.level B (srcOK S B) i).length ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.ingressAt h (S.boundaryPlan B m f t src dst hL) U i))
    (hcall : ∀ u ∈ treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i), AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    (Multiscale.BoundaryRAM.levelBill h (plan.1.1.2.look i Multiscale.BoundaryRAM.Level.blank)
        (Multiscale.BoundaryRAM.ingressAt h plan U i)).OK
        (Multiscale.BoundaryRAM.ingressAt h plan U (i+1))
        (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length ((2 * t).choose src) +
          price p (treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i))) cap ∧
      Rectangular (S.level B (srcOK S B) (i+1)).length ((2 * t).choose src)
        (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.ingressAt h plan U (i+1)) := by
  intro plan
  have hc := (cap_facts B m f t src dst hcap).2.1 (i + 1) (by omega)
  have hF : 0 < 2 * (m + S.auxDim) := by have := hS.m_pos; omega
  have hlook := ingress_look B m f t src dst hL i hi
  have hD : ∀ e < (S.ingressLevel B m i).len,
      TreeBundleRAM.parentAt (S.ingressLevel B m i) e < (S.level B (srcOK S B) i).length ∧
      (TreeBundleRAM.flagsAt (S.ingressLevel B m i) e).len = 2 * (m + S.auxDim) :=
    fun e he => S.ingress_shape B m i e he
  have hg := level_gen h f ((2 * t).choose src) _ _ (2 * (m + S.auxDim)) cap (S.ingressLevel B m i)
    (Multiscale.BoundaryRAM.ingressAt h plan U i) hF rfl hX hD
    (by change (S.level B (srcOK S B) (i + 1)).length + _ + _ + _ + 4 ≤ cap; omega) p hcall
  have hstep : Multiscale.BoundaryRAM.ingressAt h plan U (i+1) =
      (Multiscale.BoundaryRAM.levelBill h ((f, (2 * t).choose src), S.ingressLevel B m i)
        (Multiscale.BoundaryRAM.ingressAt h plan U i)).val := by
    show (Multiscale.BoundaryRAM.levelBill h (plan.1.1.2.look i Multiscale.BoundaryRAM.Level.blank)
      (Multiscale.BoundaryRAM.ingressAt h plan U i)).val = _
    rw [hlook]
  rw [hlook, hstep]
  exact hg

/-- Stage 2, the ingress loop (from `root_ok` and `ingress_level_ok` by induction). -/
theorem ingress_ok (hS : BoundarySetup S m f t src dst) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (p : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap)
    (hcall : ∀ u ∈ ingressCallbacks B m f t src, AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    (∀ i ≤ S.d, Rectangular (S.level B (srcOK S B) i).length ((2 * t).choose src)
        (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.ingressAt h plan U i)) ∧
    (∀ i < plan.1.1.2.len,
      (Multiscale.BoundaryRAM.levelBill h (plan.1.1.2.look i Multiscale.BoundaryRAM.Level.blank)
        (Multiscale.BoundaryRAM.ingressAt h plan U i)).OK
        (Multiscale.BoundaryRAM.ingressAt h plan U (i+1))
        (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length ((2 * t).choose src) +
          price p (treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i))) cap) := by
  intro plan
  have hlen : plan.1.1.2.len = S.d := Tape.len_tab _ _
  have hcall' : ∀ i < S.d, ∀ u ∈ treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i),
      AtWidth h u (p u) cap := fun i hi u hu =>
    hcall u (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hu⟩)
  have hrect : ∀ i ≤ S.d, Rectangular (S.level B (srcOK S B) i).length ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.ingressAt h plan U i) := by
    intro i hi
    induction i with
    | zero => exact (root_ok B m f t src dst hL h hS U hU cap hcap).2
    | succ i ih =>
      exact (ingress_level_ok B m f t src dst hL h hS U p cap hcap i (by omega) (ih (by omega))
        (hcall' i (by omega))).2
  refine ⟨hrect, fun i hi => ?_⟩
  rw [hlen] at hi
  exact (ingress_level_ok B m f t src dst hL h hS U p cap hcap i hi (hrect i hi.le)
    (hcall' i hi)).1

/-- Stage 3: the free rectangles on any leaf-shaped bank `X`. Gives the run, the
image, the shape and `FreePiecesRun`. -/
theorem egress_level_ok (hS : BoundarySetup S m f t src dst) (X : Data) (p : ℕ → ℕ) (cap : ℕ)
    (hcap : boundaryCap B m f t src dst ≤ cap) (i : ℕ) (hi : i < S.d)
    (hX : Rectangular (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim)))) X)
    (hcall : ∀ u ∈ treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i)),
      AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    let b := Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1 X
    b.OK b.val
        (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst) +
          price p (treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i)))) cap ∧
      Rectangular (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst)
        (2 ^ (f * (2 * (m + S.auxDim)))) b.val := by
  intro plan b
  have hk : S.d - 1 - i + 1 = S.d - i := by omega
  have hc := (cap_facts B m f t src dst hcap).2.1 (S.d - i) (by omega)
  have hF : 0 < 2 * (m + S.auxDim) := by have := hS.m_pos; omega
  have hDlen : (S.egressLevel B m (S.d - 1 - i)).len = (S.level B (dstOK S B) (S.d - i)).length := by
    show (S.level B (dstOK S B) (S.d - 1 - i + 1)).length = _
    rw [hk]
  have hD : ∀ e < (S.egressLevel B m (S.d - 1 - i)).len,
      TreeBundleRAM.parentAt (S.egressLevel B m (S.d - 1 - i)) e < (S.level B (dstOK S B) (S.d - i)).length ∧
      (TreeBundleRAM.flagsAt (S.egressLevel B m (S.d - 1 - i)) e).len = 2 * (m + S.auxDim) := by
    intro e he
    have he' : e < (S.level B (dstOK S B) (S.d - 1 - i + 1)).length := he
    obtain ⟨h1, h2⟩ := S.egressLevel_look B m (S.d - 1 - i) e he'
    rw [h1, h2, flags, Tape.len_tab]
    exact ⟨hDlen ▸ he, rfl⟩
  have hg := level_gen h f ((2 * t).choose dst) _ _ (2 * (m + S.auxDim)) cap (S.egressLevel B m (S.d - 1 - i))
    X hF rfl hX hD (by rw [hDlen]; omega) p hcall
  rw [hDlen] at hg
  have hb : b = Multiscale.BoundaryRAM.levelBill h ((f, (2 * t).choose dst), S.egressLevel B m (S.d - 1 - i)) X := by
    simp only [b, plan, egress_look B m f t src dst hL i hi]
  rw [hb]
  exact hg

/-- Stage 4, one egress fold: children of tree level `d - i` into tree level
`d - 1 - i`. Closed (no calls); no input shape is needed. -/
theorem egress_fold_ok (hS : BoundarySetup S m f t src dst) (Y : Data) (cap : ℕ)
    (hcap : boundaryCap B m f t src dst ≤ cap) (i : ℕ) (hi : i < S.d) :
    let plan := S.boundaryPlan B m f t src dst hL
    let b := Multiscale.BoundaryRAM.foldBill (Multiscale.BoundaryRAM.egressLevel plan i).2 Y
    b.OK b.val (foldWork B m f t dst i) cap ∧
      Rectangular (S.level B (dstOK S B) (S.d - 1 - i)).length ((2 * t).choose dst)
        (2 ^ (f * (2 * (m + S.auxDim)))) b.val := by
  intro plan b
  have hk : S.d - 1 - i < S.d := by omega
  have hc := (cap_facts B m f t src dst hcap).2.2 (S.d - 1 - i) hk
  have hb : b = Multiscale.BoundaryRAM.foldBill
      (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))), S.egressFold B (S.d - 1 - i)) Y := by
    simp only [b, plan, egress_look B m f t src dst hL i hi]
  have hacc0 := RectangleBankAccumulationRAM.accumulate_ok .left ((2 * t).choose dst)
    (2 ^ (f * (2 * (m + S.auxDim)))) (S.egressFold B (S.d - 1 - i)) (Tape.tab 1 (fun _ => Y))
    Multiscale.BoundaryRAM.emptyVal
  have hacc : (Multiscale.BoundaryRAM.foldBill
      (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))), S.egressFold B (S.d - 1 - i)) Y).OK
      _ _ _ := hacc0
  rw [egressFold_len] at hacc
  rw [hb]
  refine ⟨⟨rfl, hacc.time, hacc.bound.trans (by omega), hacc.valid⟩, ?_⟩
  rw [hacc.result]
  have hr := output_rect__mf114da ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
    (S.egressFold B (S.d - 1 - i)) (Tape.tab 1 (fun _ => Y)) Multiscale.BoundaryRAM.emptyVal
  rw [egressFold_len] at hr
  exact hr

/-- Stage 4, the egress loop (from `egress_level_ok` and `egress_fold_ok` by induction),
in the form `execute_ok` consumes. -/
theorem egress_ok (hS : BoundarySetup S m f t src dst) (U : Data) (p : ℕ → ℕ) (cap : ℕ)
    (hcap : boundaryCap B m f t src dst ≤ cap)
    (h0 : Rectangular (S.level B (dstOK S B) S.d).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U 0))
    (hcall : ∀ u ∈ egressCallbacks B m f t dst, AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    (∀ i ≤ S.d, Rectangular (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst)
        (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.egressAt h plan U i)) ∧
    (∀ i < plan.1.2.2.1.len,
      (Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1
          (Multiscale.BoundaryRAM.egressAt h plan U i)).valid ∧
      (Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1
          (Multiscale.BoundaryRAM.egressAt h plan U i)).peak ≤ cap ∧
      (Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1
          (Multiscale.BoundaryRAM.egressAt h plan U i)).work ≤
        treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst) +
          price p (treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i)))) ∧
    (∀ i < plan.1.2.2.1.len,
      (Multiscale.BoundaryRAM.foldBill (Multiscale.BoundaryRAM.egressLevel plan i).2
        (Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1
          (Multiscale.BoundaryRAM.egressAt h plan U i)).val).OK
        (Multiscale.BoundaryRAM.egressAt h plan U (i+1)) (foldWork B m f t dst i) cap) := by
  intro plan
  have hlen : plan.1.2.2.1.len = S.d := Tape.len_tab _ _
  have hcall' : ∀ i < S.d, ∀ u ∈ treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i)),
      AtWidth h u (p u) cap := fun i hi u hu =>
    hcall u (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hu⟩)
  have hrect : ∀ i ≤ S.d, Rectangular (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.egressAt h plan U i) := by
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      have := (egress_fold_ok B m f t src dst hL hS
        (Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1
          (Multiscale.BoundaryRAM.egressAt h plan U i)).val cap hcap i (by omega)).2
      rw [show S.d - (i + 1) = S.d - 1 - i by omega]
      exact this
  refine ⟨hrect, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hlen] at hi
    have hg := (egress_level_ok B m f t src dst hL h hS (Multiscale.BoundaryRAM.egressAt h plan U i)
      p cap hcap i hi (hrect i hi.le) (hcall' i hi)).1
    exact ⟨hg.valid, hg.bound, hg.time⟩
  · rw [hlen] at hi
    exact (egress_fold_ok B m f t src dst hL hS _ cap hcap i hi).1

/-- Stage 5: the final chirp on the egress roots. No calls. -/
theorem final_ok (hS : BoundarySetup S m f t src dst) (U : Data) (cap : ℕ)
    (hcap : boundaryCap B m f t src dst ≤ cap)
    (hX : Rectangular (S.level B (dstOK S B) 0).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim))))
      (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U
        (S.boundaryPlan B m f t src dst hL).1.2.2.1.len)) :
    let plan := S.boundaryPlan B m f t src dst hL
    (Multiscale.BoundaryRAM.phaseBill h plan.1.2.2.2 (Multiscale.BoundaryRAM.egressAt h plan U plan.1.2.2.1.len)).OK
        (Multiscale.BoundaryRAM.freeOut h plan U) (chirpWork (S := S) m f ((2 * t).choose dst)) cap ∧
      Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (Multiscale.BoundaryRAM.freeOut h plan U) := by
  intro plan
  have hH : 0 < m + S.auxDim := by have := hS.m_pos; omega
  have hc := (cap_facts B m f t src dst hcap).1
  rw [level_zero_length] at hX
  have hg := chirp_gen h m f ((2 * t).choose dst) hH _ hX cap (by omega)
  exact hg

end
end Multiscale.Shape


