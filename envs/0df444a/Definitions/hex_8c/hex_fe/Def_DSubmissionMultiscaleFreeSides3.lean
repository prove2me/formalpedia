-- Prove2me | Definitions.hex_8c.hex_fe.Def_DSubmissionMultiscaleFreeSides3
-- name    : DSubmissionMultiscaleFreeSides3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:07:04.303076+00:00
-- url     : https://prove2.me/theorems/8cfec57a-7078-5acf-bc09-1081b6da07e9
-- title:
--   D module Submission.Multiscale.FreeSides
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
import Definitions.hex_e8.hex_9a.Def_DSubmissionMultiscalePhaseValue3
import Definitions.hex_f8.hex_a0.Def_DSubmissionMultiscaleFreeBundleZero
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The ingress and egress sides of the free part

Ingress tree, rectangles, egress tree and chirps compose to the free target:
for every destination label `w`, row `r` and address `y`,
`freeOut = Σ_v freeTarget(v, w) · Σ_j [rank ≠ 0] Σ_x bundle(v, w, j)(y, x) · U_v`. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.BundleFiberSemantics (entry)
noncomputable section

/-! ## Values of the stage bills -/

theorem acc_val (z : (RectangleBankAccumulationRAM.Input .left).T) :
    (run (RectangleBankAccumulationRAM.accumulate .left) z).val =
      RectangleBankAccumulationRAM.output z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 := by
  obtain ⟨⟨Bn, V⟩, D, X, U⟩ := z
  exact (RectangleBankAccumulationRAM.accumulate_ok .left Bn V D X U).result

theorem output_rect__meb7dd2 (Bn V : ℕ) (D : RectangleBankAccumulationRAM.Lists)
    (Xs : RectangleBankAccumulationRAM.Pieces) (U : Data) :
    Rectangular D.len Bn V (RectangleBankAccumulationRAM.output Bn V D Xs U) := by
  refine ⟨rfl, fun l hl => ?_⟩
  simp only [RectangleBankAccumulationRAM.output, Tape.look_tab, if_pos hl, Tape.len_tab, true_and]
  intro r hr
  rw [if_pos hr]
  rfl

/-- The prepared rectangles always produce a bank of the directory's shape. -/
theorem prepared_rect (h : Handler ChildPort) (P : PreparedGradeBoundaryRAM.Plan.T) (X : Data) :
    Rectangular P.2.2.1.len P.1.1 P.1.2 (Multiscale.BoundaryRAM.preparedBill h P X).val := by
  obtain ⟨z, hz, h1, h2⟩ : ∃ z : (RectangleBankAccumulationRAM.Input .left).T,
      (Multiscale.BoundaryRAM.preparedBill h P X).val =
        (run (RectangleBankAccumulationRAM.accumulate .left) z).val ∧
      z.1 = P.1 ∧ z.2.1 = P.2.2.1 := ⟨_, rfl, rfl, rfl⟩
  rw [hz, acc_val, h1, h2]
  exact output_rect__meb7dd2 _ _ _ _ _

/-- A tree level evaluates to its image when every node has a callback contract. -/
theorem levelBill_val (h : Handler ChildPort) (f R W V F : ℕ)
    (D : Tape TreeBundleRAM.Descriptor.T) (X : Data)
    (hF : 0 < F) (hV : V = 2 ^ (f * F)) (shape : Rectangular W R V X)
    (hD : ∀ e < D.len, TreeBundleRAM.parentAt D e < W ∧ (TreeBundleRAM.flagsAt D e).len = F)
    (price : ℕ → ℕ) (cap : ℕ)
    (hc : ∀ e < D.len, RectangleCallbackLedgerRAM.AtWidth h
      (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card) (price e) cap) :
    (Multiscale.BoundaryRAM.levelBill h ((f, R), D) X).val = TreeBundleRAM.image h f R D X := by
  refine (TreeBundleRAM.step_ok h f R W V F (D.len + R + V + F + 4 + cap) D X hF hV shape hD
    (by omega) ?_).result
  intro e he r _ b _
  have hFl : 0 < (TreeBundleRAM.flagsAt D e).len := (hD e he).2 ▸ hF
  have hx : (AdaptiveAxisPassRAM.gathered (ChargedRectangleBundlesRAM.childInput
      (TreeBundleRAM.flagsAt D e) f (TreeBundleRAM.dataRow D X e r)) b).len =
      2 ^ (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt D e)).card) :=
    (LinearBundleRAM.dimensions (TreeBundleRAM.flagsAt D e) f hFl).1
  have hok := RectangleCallbackLedgerRAM.actual_child (hc e he) _ hx
  exact ⟨hok.valid, hok.bound.trans (by omega)⟩

/-! ## Tree values with contracts only below the target level -/

theorem ingress_value' (h : Handler ChildPort) (f R : ℕ)
    (levels : ℕ → Tape TreeBundleRAM.Descriptor.T)
    (X0 : Data) (V F : ℕ) (W : ℕ → ℕ) (N : ℕ) (hF : 0 < F) (hV : V = 2 ^ (f * F))
    (h0 : Rectangular (W 0) R V X0) (hlen : ∀ n, (levels n).len = W (n+1))
    (hD : ∀ n, ∀ e < W (n+1), TreeBundleRAM.parentAt (levels n) e < W n ∧
      (TreeBundleRAM.flagsAt (levels n) e).len = F)
    (hdis : ∀ n, ∀ e < W (n+1), ∀ i,
      LinearBundleRAM.selected (TreeBundleRAM.flagsAt (levels n) e) i = true →
      TreeValue.picksOf levels n (TreeBundleRAM.parentAt (levels n) e) i = false)
    (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hc : ∀ n < N, ∀ e < W (n+1), RectangleCallbackLedgerRAM.AtWidth h
      (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (levels n) e)).card) (price n e) cap)
    (r : ℕ) (hr : r < R) (n : ℕ) (hn : n ≤ N) :
    ∀ e < W n, ∀ y : Bits (f * F),
      cell (TreeValue.chain h f R levels X0 n) e r ((bits (f * F)).loc y) =
        ∑ x : Bits (f * F), entry (TreeValue.picksOf levels n e) y x *
          cell X0 (TreeValue.rootOf levels n e) r ((bits (f * F)).loc x) := by
  induction n with
  | zero =>
    intro e _ y
    classical
    have hent (x : Bits (f * F)) : entry (TreeValue.picksOf levels 0 e) y x = if x = y then 1 else 0 := by
      unfold entry
      by_cases hxy : x = y
      · subst hxy; simp [TreeValue.picksOf, sign]
      · have hne : ¬ ∀ i, x i = y i := fun hall => hxy (funext hall)
        simp [TreeValue.picksOf, hxy, hne]
    simp [hent, TreeValue.chain, TreeValue.rootOf]
  | succ n ih =>
    intro e he y
    have ih := ih (by omega)
    have hshape := TreeValue.chain_rectangular h f R levels X0 V F W hV h0 hlen hD n
    have he' : e < (levels n).len := by rw [hlen n]; exact he
    have hD' : ∀ e < (levels n).len, TreeBundleRAM.parentAt (levels n) e < W n ∧
        (TreeBundleRAM.flagsAt (levels n) e).len = F :=
      fun e he => hD n e (by rw [← hlen n]; exact he)
    have hk := TreeBundleRAM.image_kernel h f R V F (levels n) (TreeValue.chain h f R levels X0 n)
      (W n) hF hV hshape hD' e r he' hr (price n e) cap (hc n (by omega) e he) y
    change cell (TreeBundleRAM.image h f R (levels n) (TreeValue.chain h f R levels X0 n)) e r _ = _
    unfold cell
    rw [hk]
    have hp := (hD n e he).1
    have hrow (x : Bits (f * F)) :
        (TreeBundleRAM.dataRow (levels n) (TreeValue.chain h f R levels X0 n) e r).look
          ((bits (f * F)).loc x) 0 =
        cell (TreeValue.chain h f R levels X0 n) (TreeBundleRAM.parentAt (levels n) e) r
          ((bits (f * F)).loc x) := rfl
    simp_rw [hrow, ih (TreeBundleRAM.parentAt (levels n) e) hp]
    rw [TreeKernel.apply_comp _ _ (hdis n e he)]
    rfl

theorem egress_value' (h : Handler ChildPort) (f R V : ℕ)
    (Ds : ℕ → Tape TreeBundleRAM.Descriptor.T)
    (Dirs : ℕ → RectangleBankAccumulationRAM.Lists) (X0 : Data) (F : ℕ) (W : ℕ → ℕ) (N : ℕ)
    (hF : 0 < F) (hV : V = 2 ^ (f * F)) (h0 : Rectangular (W 0) R V X0)
    (hlen : ∀ n, (Dirs n).len = W (n+1))
    (hD : ∀ n < N, (Ds n).len = W n ∧ ∀ e < W n, TreeBundleRAM.parentAt (Ds n) e = e ∧
      (TreeBundleRAM.flagsAt (Ds n) e).len = F)
    (hdir : ∀ n < N, ∀ e < W (n+1), ∀ j < ((Dirs n).look e (Tape.empty _)).len,
      (((Dirs n).look e (Tape.empty _)).look j (0,0)).1 = 0 ∧
      (((Dirs n).look e (Tape.empty _)).look j (0,0)).2 < W n)
    (hdis : ∀ n < N, ∀ e < W (n+1), ∀ j < ((Dirs n).look e (Tape.empty _)).len,
      let c := (((Dirs n).look e (Tape.empty _)).look j (0,0)).2
      ∀ lp ∈ TreeValue.paths Ds Dirs n c, ∀ i,
        LinearBundleRAM.selected (TreeBundleRAM.flagsAt (Ds n) c) i = true → lp.2 i = false)
    (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hc : ∀ n < N, ∀ e < W n, RectangleCallbackLedgerRAM.AtWidth h
      (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (Ds n) e)).card) (price n e) cap)
    (r : ℕ) (hr : r < R) (n : ℕ) (hn : n ≤ N) :
    ∀ e < W n, ∀ y : Bits (f * F),
      cell (TreeValue.egressChain h f R V Ds Dirs X0 n) e r ((bits (f * F)).loc y) =
        ((TreeValue.paths Ds Dirs n e).map fun lp => ∑ x : Bits (f * F), entry lp.2 y x *
          cell X0 lp.1 r ((bits (f * F)).loc x)).sum := by
  induction n with
  | zero =>
    intro e _ y
    classical
    have hent (x : Bits (f * F)) : entry (fun _ => false) y x = if x = y then 1 else 0 := by
      unfold entry
      by_cases hxy : x = y
      · subst hxy; simp [sign]
      · have hne : ¬ ∀ i, x i = y i := fun hall => hxy (funext hall)
        simp [hxy, hne]
    simp [hent, TreeValue.egressChain, TreeValue.paths]
  | succ n ih =>
    intro e he y
    have hnN : n < N := by omega
    have ih := ih (by omega)
    have hshape := TreeValue.egressChain_rectangular h f R V Ds Dirs X0 W h0 hlen n
    have he' : e < (Dirs n).len := by rw [hlen n]; exact he
    have hD' : ∀ e < (Ds n).len, TreeBundleRAM.parentAt (Ds n) e < W n ∧
        (TreeBundleRAM.flagsAt (Ds n) e).len = F := by
      intro e he
      rw [(hD n hnN).1] at he
      exact ⟨by rw [((hD n hnN).2 e he).1]; exact he, ((hD n hnN).2 e he).2⟩
    have hdir' : ∀ e < (Dirs n).len, ∀ j < ((Dirs n).look e (Tape.empty _)).len,
        (((Dirs n).look e (Tape.empty _)).look j (0,0)).1 = 0 ∧
        (((Dirs n).look e (Tape.empty _)).look j (0,0)).2 < (Ds n).len := by
      intro e he j hj
      rw [hlen n] at he
      rw [(hD n hnN).1]
      exact hdir n hnN e he j hj
    have hc' : ∀ e < (Ds n).len, RectangleCallbackLedgerRAM.AtWidth h
        (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (Ds n) e)).card) (price n e) cap := by
      intro e he
      rw [(hD n hnN).1] at he
      exact hc n hnN e he
    have hf := (TreeValue.fold_value h f R (Ds n) (Dirs n) (TreeValue.egressChain h f R V Ds Dirs X0 n)
      (W n) V F hF hV hshape hD' hdir' (price n) cap hc' e r he' hr y).2
    change cell (TreeValue.foldStep h f R (Ds n) (Dirs n) V
      (TreeValue.egressChain h f R V Ds Dirs X0 n)) e r _ = _
    rw [hf]
    simp only [TreeValue.paths]
    rw [TreeValue.sum_range_flatMap]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hcW := (hdir n hnN e he j hj').2
    rw [((hD n hnN).2 _ hcW).1]
    simp_rw [ih _ hcW]
    rw [TreeValue.sum_mul_listSum, List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro lp hlp
    exact TreeKernel.apply_comp _ _ (fun i hi => hdis n hnN e he j hj' lp hlp i hi) _ y

variable {S : Shape} (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-- Callback widths of every tree node of the plan. -/
def TreeWidths (price : ℕ → ℕ → ℕ) (cap : ℕ) : Prop :=
  (∀ n < S.d, ∀ e < (S.level B (srcOK S B) (n+1)).length, RectangleCallbackLedgerRAM.AtWidth h
    (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.ingressLevel B m n) e)).card) (price n e) cap) ∧
  (∀ n < S.d, ∀ e < (S.level B (dstOK S B) (n+1)).length, RectangleCallbackLedgerRAM.AtWidth h
    (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.egressLevel B m n) e)).card) (price (S.d + n) e) cap)

theorem leaves_value (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (e : ℕ) (he : e < (S.level B (srcOK S B) S.d).length) (r : ℕ) (hr : r < (2 * t).choose src)
    (x' : Bits (f * (2 * (m + S.auxDim)))) :
    let nd := (S.level B (srcOK S B) S.d).getD e (S.labelOf 0, [])
    cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U) e r ((bits _).loc x') =
      ∑ x0 : Addr S m f, entry (S.pathPick B m 1 nd.2 nd.1 0 S.d) x' (original m S.auxDim f x0) *
        sign (auxChirp x0) * cell U (S.labelCode nd.1) r ((bits _).loc (original m S.auxDim f x0)) := by
  dsimp only
  have hF : 0 < 2 * (m + S.auxDim) := by omega
  have hW0 : (S.level B (srcOK S B) 0).length = 2 ^ S.labelBits := by simp [level, labels]
  have hc0 := chirp_value h hf hH ((2 * t).choose src) U hU
  dsimp only at hc0
  obtain ⟨hX0, hX0v⟩ := hc0
  have h0 : Rectangular (S.level B (srcOK S B) 0).length ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim))))
      (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f ((2 * t).choose src)) U).val := by
    rw [hW0]; exact hX0
  have hlen : ∀ n, (S.ingressLevel B m n).len = (S.level B (srcOK S B) (n+1)).length :=
    fun _ => rfl
  have hD : ∀ n, ∀ e < (S.level B (srcOK S B) (n+1)).length,
      TreeBundleRAM.parentAt (S.ingressLevel B m n) e < (S.level B (srcOK S B) n).length ∧
      (TreeBundleRAM.flagsAt (S.ingressLevel B m n) e).len = 2 * (m + S.auxDim) :=
    fun n e he => S.ingress_shape B m n e he
  have hchain : ∀ n ≤ S.d,
      Multiscale.BoundaryRAM.ingressAt h (S.boundaryPlan B m f t src dst hL) U n =
      TreeValue.chain h f ((2 * t).choose src) (S.ingressLevel B m)
        (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f ((2 * t).choose src)) U).val n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlook : (S.boundaryPlan B m f t src dst hL).1.1.2.look n
          Multiscale.BoundaryRAM.Level.blank = ((f, (2 * t).choose src), S.ingressLevel B m n) := by
        show (Tape.tab S.d fun i => ((f, (2 * t).choose src), S.ingressLevel B m i)).look n _ = _
        rw [Tape.look_tab, if_pos (by omega)]
      show (Multiscale.BoundaryRAM.levelBill h
        ((S.boundaryPlan B m f t src dst hL).1.1.2.look n Multiscale.BoundaryRAM.Level.blank)
        (Multiscale.BoundaryRAM.ingressAt h (S.boundaryPlan B m f t src dst hL) U n)).val = _
      rw [hlook, ih (by omega)]
      exact levelBill_val h f _ _ _ _ _ _ hF rfl
        (TreeValue.chain_rectangular h f _ _ _ _ _ (fun n => (S.level B (srcOK S B) n).length) rfl
          h0 hlen hD n)
        (hD n) (price n) cap (fun e he => hw.1 n (by omega) e he)
  rw [show Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U = _ from
      hchain S.d le_rfl,
    ingress_value' h f _ _ _ _ _ (fun n => (S.level B (srcOK S B) n).length) S.d hF rfl h0 hlen hD
      (fun n e he i hi => S.ingress_disjoint B m n e he i hi) price cap hw.1 r hr S.d le_rfl e he x']
  have hpath := S.ingress_path B m S.d e he
  dsimp only at hpath
  obtain ⟨hroot, hpick⟩ := hpath
  rw [hroot, hpick, ← (original m S.auxDim f).sum_comp]
  refine sum_congr rfl fun x0 _ => ?_
  simp only [hX0v _ (S.labelCode_lt _) r hr x0, mul_assoc]

open Classical in
theorem egress_side (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (w : S.Label) (r : ℕ) (hr : r < (2 * t).choose dst) (y : Addr S m f) :
    let leaves := S.level B (dstOK S B) S.d
    let plan := S.boundaryPlan B m f t src dst hL
    cell (Multiscale.BoundaryRAM.freeOut h plan U) (S.labelCode w) r
        ((bits _).loc (original m S.auxDim f y)) =
      sign (auxChirp y) * ∑ l ∈ (range leaves.length).filter (fun l => (leaves.getD l (S.labelOf 0, [])).1 = w),
        ∑ y' : Bits (f * (2 * (m + S.auxDim))),
          entry (S.pathPick B m 0 (leaves.getD l (S.labelOf 0, [])).2 w 0 S.d) (original m S.auxDim f y) y' *
            cell (Multiscale.BoundaryRAM.egressAt h plan U 0) l r ((bits _).loc y') := by
  dsimp only
  have hF : 0 < 2 * (m + S.auxDim) := by omega
  have hlen : ∀ n, (S.egressDirs B n).len = (S.level B (dstOK S B) (S.d - (n+1))).length := by
    intro n
    unfold egressDirs
    rw [egressFold_len, show S.d - 1 - n = S.d - (n+1) by omega]
  have hDlen : ∀ n < S.d, (S.egressDs B m n).len = (S.level B (dstOK S B) (S.d - n)).length := by
    intro n hn
    show (S.level B (dstOK S B) (S.d - 1 - n + 1)).length = _
    rw [show S.d - 1 - n + 1 = S.d - n by omega]
  have hD : ∀ n < S.d, (S.egressDs B m n).len = (S.level B (dstOK S B) (S.d - n)).length ∧
      ∀ e < (S.level B (dstOK S B) (S.d - n)).length,
        TreeBundleRAM.parentAt (S.egressDs B m n) e = e ∧
        (TreeBundleRAM.flagsAt (S.egressDs B m n) e).len = 2 * (m + S.auxDim) :=
    fun n hn => ⟨hDlen n hn, fun e he => (S.egress_shape B m n e hn he).2⟩
  have hdir : ∀ n < S.d, ∀ e < (S.level B (dstOK S B) (S.d - (n+1))).length,
      ∀ j < ((S.egressDirs B n).look e (Tape.empty _)).len,
      (((S.egressDirs B n).look e (Tape.empty _)).look j (0,0)).1 = 0 ∧
      (((S.egressDirs B n).look e (Tape.empty _)).look j (0,0)).2 <
        (S.level B (dstOK S B) (S.d - n)).length :=
    fun n hn e he j hj => (S.egress_dirs B n hn).2 e (by rw [hlen]; exact he) j hj
  have hc : ∀ n < S.d, ∀ e < (S.level B (dstOK S B) (S.d - n)).length,
      RectangleCallbackLedgerRAM.AtWidth h
        (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt (S.egressDs B m n) e)).card)
        (price (S.d + (S.d - 1 - n)) e) cap := by
    intro n hn e he
    exact hw.2 (S.d - 1 - n) (by omega) e (by rw [show S.d - 1 - n + 1 = S.d - n by omega]; exact he)
  have h0 : Rectangular (S.level B (dstOK S B) (S.d - 0)).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim))))
      (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U 0) :=
    prepared_rect h (S.freePrepared B m f t src dst) _
  have hchain : ∀ n ≤ S.d,
      Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U n =
      TreeValue.egressChain h f ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (S.egressDs B m) (S.egressDirs B)
        (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U 0) n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hlook : Multiscale.BoundaryRAM.egressLevel (S.boundaryPlan B m f t src dst hL) n =
          (((f, (2 * t).choose dst), S.egressDs B m n),
            (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))), S.egressDirs B n)) := by
        show (Tape.tab S.d fun i => (((f, (2 * t).choose dst), S.egressLevel B m (S.d - 1 - i)),
          (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))), S.egressFold B (S.d - 1 - i)))).look n
          _ = _
        rw [Tape.look_tab, if_pos (by omega)]
        rfl
      show (Multiscale.BoundaryRAM.foldBill
        (Multiscale.BoundaryRAM.egressLevel (S.boundaryPlan B m f t src dst hL) n).2
        (Multiscale.BoundaryRAM.levelBill h
          (Multiscale.BoundaryRAM.egressLevel (S.boundaryPlan B m f t src dst hL) n).1
          (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U n)).val).val = _
      rw [hlook, ih (by omega)]
      have hD' : ∀ e < (S.egressDs B m n).len,
          TreeBundleRAM.parentAt (S.egressDs B m n) e < (S.level B (dstOK S B) (S.d - n)).length ∧
          (TreeBundleRAM.flagsAt (S.egressDs B m n) e).len = 2 * (m + S.auxDim) := by
        intro e he
        rw [hDlen n (by omega)] at he
        obtain ⟨h1, h2⟩ := (hD n (by omega)).2 e he
        exact ⟨by rw [h1]; exact he, h2⟩
      dsimp only
      rw [levelBill_val h f _ _ _ _ _ _ hF rfl
        (TreeValue.egressChain_rectangular h f _ _ _ _ _
          (fun n => (S.level B (dstOK S B) (S.d - n)).length) h0 hlen n)
        hD' (price (S.d + (S.d - 1 - n))) cap
        (fun e he => hc n (by omega) e (hDlen n (by omega) ▸ he))]
      exact acc_val _
  have hW0 : (S.level B (dstOK S B) 0).length = 2 ^ S.labelBits := by simp [level, labels]
  have hlw : S.labelCode w < (S.level B (dstOK S B) (S.d - S.d)).length := by
    rw [Nat.sub_self, hW0]; exact S.labelCode_lt w
  have hd : Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
      (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U S.d) := by
    rw [hchain S.d le_rfl, ← hW0]
    simpa only [Nat.sub_self] using TreeValue.egressChain_rectangular h f _ _ _ _ _
      (fun n => (S.level B (dstOK S B) (S.d - n)).length) h0 hlen S.d
  have hcv := chirp_value h hf hH ((2 * t).choose dst) _ hd
  dsimp only at hcv
  rw [show Multiscale.BoundaryRAM.freeOut h (S.boundaryPlan B m f t src dst hL) U =
      (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f ((2 * t).choose dst))
        (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U S.d)).val from rfl,
    hcv.2 _ (S.labelCode_lt w) r hr y, hchain S.d le_rfl,
    egress_value' h f _ _ _ _ _ _ (fun n => (S.level B (dstOK S B) (S.d - n)).length) S.d hF rfl h0
      hlen hD hdir (fun n hn e he j hj => S.egress_disjoint B m n e hn he j hj)
      (fun n e => price (S.d + (S.d - 1 - n)) e) cap hc r hr S.d le_rfl _ hlw]
  have hnd : (S.level B (dstOK S B) 0).getD (S.labelCode w) (S.labelOf 0, []) = (w, []) := by
    simp [level, labels, S.labelCode_lt w, S.labelOf_labelCode w]
  have hp := S.egress_paths B m S.d (S.labelCode w) le_rfl hlw
    (fun l P => ∑ x : Bits (f * (2 * (m + S.auxDim))), entry P (original m S.auxDim f y) x *
      cell (Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U 0) l r
        ((bits _).loc x))
  simp only [Nat.sub_self, hnd, List.nil_prefix, and_true] at hp
  rw [hp]

end
end Multiscale.Shape


