-- Prove2me | Definitions.hex_ba.hex_08.Def_DSubmissionCubeEdgeValueFree
-- name    : DSubmissionCubeEdgeValueFree
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T11:09:25.5827+00:00
-- url     : https://prove2.me/theorems/ba0859a3-0f90-505b-9b0c-ac9a9f685d84
-- title:
--   D module Submission.Cube.EdgeValueFree
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_88.hex_73.Def_DSubmissionCubeEdgeValueRect
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_b4.hex_02.Def_DSubmissionAdaptiveNativeLinearCoverRoundRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_5f.hex_c9.Def_DSubmissionMultiscaleTwoStage
import Definitions.hex_06.hex_f7.Def_DSubmissionMultiscaleRectangleKernel
import Definitions.hex_0a.hex_e8.Def_DSubmissionMultiscaleFreeSides2
import Definitions.hex_93.hex_2b.Def_DSubmissionMultiscaleKeyFacts2
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_5d.hex_87.Def_DSubmissionMultiscaleFreeValue2

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The free part of one cube edge

Egress side for an arbitrary leaf bank (`egress_side1`, a copy of `FreeSides.egress_side`
with the egress initial bank given), and the free value of one edge (`free_value1`, the
one-query version of `FreeValue.free_value`): for every destination label `w` and
address `y`,
`freeFinish(mix_j(prep U)) = Σ_v freeTarget(v, w) · Σ_x bundle(v, w, j)(y, x) · U_v(x)`. -/

namespace Cube.Edge
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
open AdaptiveDFT.BundleFiberSemantics (entry)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open Multiscale Multiscale.Shape
open Multiscale.Shape
open Multiscale.Shape
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-! ## Egress from an arbitrary leaf bank -/

/-- The free destination side from an arbitrary leaf bank has the shape of a row bank. -/
theorem freeOut_rect1 (src dst : ℕ) (hf : 0 < f) (hH : 0 < m + S.auxDim) (X0 : Data)
    (hX0 : Rectangular (S.level B (dstOK S B) S.d).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim)))) X0)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
      (Multiscale.BoundaryRAM.phaseBill h plan.1.2.2.2 (egressFrom h plan X0 plan.1.2.2.1.len)).val := by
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
      (2 ^ (f * (2 * (m + S.auxDim)))) X0 := by simpa only [Nat.sub_zero] using hX0
  have hchain : ∀ n ≤ S.d,
      egressFrom h (S.boundaryPlan B m f t src dst hL) X0 n =
      TreeValue.egressChain h f ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (S.egressDs B m) (S.egressDirs B) X0 n := by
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
          (egressFrom h (S.boundaryPlan B m f t src dst hL) X0 n)).val).val = _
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
  have hd : Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
      (egressFrom h (S.boundaryPlan B m f t src dst hL) X0 S.d) := by
    rw [hchain S.d le_rfl, ← hW0]
    simpa only [Nat.sub_self] using TreeValue.egressChain_rectangular h f _ _ _ _ _
      (fun n => (S.level B (dstOK S B) (S.d - n)).length) h0 hlen S.d
  have hcv := chirp_value h hf hH ((2 * t).choose dst) _ hd
  dsimp only at hcv
  have hlen' : (S.boundaryPlan B m f t src dst hL).1.2.2.1.len = S.d := Tape.len_tab _ _
  rw [hlen', show (S.boundaryPlan B m f t src dst hL).1.2.2.2 = S.chirpPhase m f ((2 * t).choose dst) from rfl]
  exact hcv.1

open Classical in
theorem egress_side1 (src dst : ℕ) (hf : 0 < f) (hH : 0 < m + S.auxDim) (X0 : Data)
    (hX0 : Rectangular (S.level B (dstOK S B) S.d).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim)))) X0)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (w : S.Label) (r : ℕ) (hr : r < (2 * t).choose dst) (y : Addr S m f) :
    let leaves := S.level B (dstOK S B) S.d
    let plan := S.boundaryPlan B m f t src dst hL
    cell (Multiscale.BoundaryRAM.phaseBill h plan.1.2.2.2 (egressFrom h plan X0 plan.1.2.2.1.len)).val
        (S.labelCode w) r ((bits _).loc (original m S.auxDim f y)) =
      sign (auxChirp y) * ∑ l ∈ (range leaves.length).filter (fun l => (leaves.getD l (S.labelOf 0, [])).1 = w),
        ∑ y' : Bits (f * (2 * (m + S.auxDim))),
          entry (S.pathPick B m 0 (leaves.getD l (S.labelOf 0, [])).2 w 0 S.d) (original m S.auxDim f y) y' *
            cell X0 l r ((bits _).loc y') := by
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
      (2 ^ (f * (2 * (m + S.auxDim)))) X0 := by simpa only [Nat.sub_zero] using hX0
  have hchain : ∀ n ≤ S.d,
      egressFrom h (S.boundaryPlan B m f t src dst hL) X0 n =
      TreeValue.egressChain h f ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (S.egressDs B m) (S.egressDirs B) X0 n := by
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
          (egressFrom h (S.boundaryPlan B m f t src dst hL) X0 n)).val).val = _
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
      (egressFrom h (S.boundaryPlan B m f t src dst hL) X0 S.d) := by
    rw [hchain S.d le_rfl, ← hW0]
    simpa only [Nat.sub_self] using TreeValue.egressChain_rectangular h f _ _ _ _ _
      (fun n => (S.level B (dstOK S B) (S.d - n)).length) h0 hlen S.d
  have hcv := chirp_value h hf hH ((2 * t).choose dst) _ hd
  dsimp only at hcv
  have hlen' : (S.boundaryPlan B m f t src dst hL).1.2.2.1.len = S.d := Tape.len_tab _ _
  rw [hlen', show (S.boundaryPlan B m f t src dst hL).1.2.2.2 = S.chirpPhase m f ((2 * t).choose dst) from rfl,
    hcv.2 _ (S.labelCode_lt w) r hr y, hchain S.d le_rfl,
    egress_value' h f _ _ _ _ _ _ (fun n => (S.level B (dstOK S B) (S.d - n)).length) S.d hF rfl h0
      hlen hD hdir (fun n hn e he j hj => S.egress_disjoint B m n e hn he j hj)
      (fun n e => price (S.d + (S.d - 1 - n)) e) cap hc r hr S.d le_rfl _ hlw]
  have hnd : (S.level B (dstOK S B) 0).getD (S.labelCode w) (S.labelOf 0, []) = (w, []) := by
    simp [level, labels, S.labelCode_lt w, S.labelOf_labelCode w]
  have hp := S.egress_paths B m S.d (S.labelCode w) le_rfl hlw
    (fun l P => ∑ x : Bits (f * (2 * (m + S.auxDim))), entry P (original m S.auxDim f y) x *
      cell X0 l r ((bits _).loc x))
  simp only [Nat.sub_self, hnd, List.nil_prefix, and_true] at hp
  rw [hp]

/-- The leaf bank always has the directory's shape. -/
theorem leafBank_rect (Bs : Tape Data) :
    Rectangular (S.level B (dstOK S B) S.d).length ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
      (leafBank B m f t h Bs) :=
  output_rect__meb7dd2 _ _ (S.freeDirectory B) _ _

theorem freeFinish_rect (hf : 0 < f) (hH : 0 < m + S.auxDim) (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hw : TreeWidths B m f h price cap) (Bs : Tape Data) :
    Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
      (freeFinish B m f t hL h Bs) :=
  freeOut_rect1 B m f t hL h 0 0 hf hH _ (leafBank_rect B m f t h Bs) price cap hw

/-! ## One edge -/

/-- One source label's contribution: the crossed bundle of query `j`. -/
def rowSum1 (j : Fin m) (U : Data) (w : S.Label) (y : Addr S m f) (v : S.Label) : ℂ :=
  ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle v w j y x *
    cell U (S.labelCode v) 0 ((bits _).loc (original m S.auxDim f x))

theorem alg_1 {ι : Type*} [Fintype ι] (s c M : ℂ) (e A : ι → ℂ) :
    s * ∑ i, e i * (c * M * A i) = c * M * (s * ∑ i, e i * A i) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem term_value1 (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w)
    (b : RectangleAction.Local (S.ell σ)) (j : Fin m) (y : Addr S m f) :
    sign (auxChirp y) * ∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
      (((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (S.localOf B σ w + b) *
          ∑ x : Bits (f * (2 * (m + S.auxDim))),
            S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
              cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t 0 0 hL) U)
                (S.leafIndex B σ (S.srcLabel B σ b)) 0 ((bits _).loc x)) =
    ((B.freeMask σ (S.srcLabel B σ b) w : ℚ) : ℂ) * rowSum1 m f hL j U w y (S.srcLabel B σ b) := by
  rw [mask_eq B σ hσ w hd b]
  by_cases hfm : B.freeMask σ (S.srcLabel B σ b) w = 0
  · simp [hfm]
  have hc := hfm
  rw [B.freeMask_rect] at hc
  obtain ⟨-, hs, -, hk⟩ : σ.Valid ∧ B.Src σ (S.srcLabel B σ b) ∧ B.Dst σ w ∧
      B.Kernel σ (fun p => S.srcLabel B σ b p + w p) := by
    by_contra hn
    exact hc (if_neg hn)
  have hc0 : ((2 : ℂ) ^ ((S.auxDim + 1) * f)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  have hj : sign (auxChirp y) * ∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
        ∑ x : Bits (f * (2 * (m + S.auxDim))),
          S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
            cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t 0 0 hL) U)
              (S.leafIndex B σ (S.srcLabel B σ b)) 0 ((bits _).loc x) =
      (2 : ℂ) ^ ((S.auxDim + 1) * f) * rowSum1 m f hL j U w y (S.srcLabel B σ b) := by
    simp only [leaf_cell B m f t 0 0 hL h hf hH U hU price cap hw σ hσ _ hs _ hr0]
    rw [alg_x]
    simp only [pair_value B m f hL σ hσ w hd b hk j y]
    rw [rowSum1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [alg_1, hj]
  generalize (2 : ℂ) ^ ((S.auxDim + 1) * f) = c at hc0 ⊢
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel_left₀ hc0]

theorem key_value1 (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w) (j : Fin m) (y : Addr S m f) :
    sign (auxChirp y) * (∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
      ∑ b : RectangleAction.Local (S.ell σ),
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (S.localOf B σ w + b) *
          ∑ x : Bits (f * (2 * (m + S.auxDim))),
            S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
              cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t 0 0 hL) U)
                (S.leafIndex B σ (S.srcLabel B σ b)) 0 ((bits _).loc x)) =
    ∑ v : S.Label, ((B.freeMask σ v w : ℚ) : ℂ) * rowSum1 m f hL j U w y v := by
  rw [alg_b]
  rw [Finset.sum_congr rfl fun b _ =>
    term_value1 B m f t hL h hf hH U hU price cap hw σ hσ w hd b j y]
  exact reindex B σ hσ w _

open Classical in
theorem leaf_value1 (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (j : Fin m) (Bs : Tape Data)
    (hBs : ∀ k < nKeys B, Bs.look k (Tape.empty _) =
      mixFree B m f t (keyAt B k) j
        (srcImage B m f t h (keyAt B k) (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t 0 0 hL) U)))
    (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap)
    (w : S.Label) (y : Addr S m f)
    (l : ℕ) (hl : l < (S.level B (dstOK S B) S.d).length)
    (hlw : ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).1 = w) :
    sign (auxChirp y) * ∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).2 w 0 S.d)
        (original m S.auxDim f y) y' *
      cell (leafBank B m f t h Bs) l 0 ((bits _).loc y') =
    ∑ σ ∈ (S.keyList B).toFinset,
      if S.keyStates σ = ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).2 ∧ B.Dst σ w then
        ∑ v : S.Label, ((B.freeMask σ v w : ℚ) : ℂ) * rowSum1 m f hL j U w y v else 0 := by
  have hv := fun y' => free_rects_value1 B m f t h hf _ j Bs hBs rp cap hc hcap l hl y'
  dsimp only at hv
  simp only [hv, hlw, list_sum_filter _ (keyList_nodup B)]
  rw [alg_out]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  split_ifs with hp
  · obtain ⟨hks, hd⟩ := hp
    rw [← hks]
    exact key_value1 B m f t hL h hf hH U hU price cap hw σ (List.mem_toFinset.mp hσ) w hd j y
  · rfl

/-- The free value of one edge: the destination side of the one-query contribution
of the source side of `U`. -/
theorem free_value1 (hf : 0 < f) (hm : 0 < m) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (hcov : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose 0 + S.ell σ + 5 ≤ cap)
    (j : Fin m) (w : S.Label) (y : Addr S m f) :
    cell (freeFinish B m f t hL h (mixV B m f t hL h j (prepV B m f t hL h U)).2) (S.labelCode w) 0
        ((bits _).loc (original m S.auxDim f y)) =
      ∑ v : S.Label, ((S.freeTarget v w : ℚ) : ℂ) * rowSum1 m f hL j U w y v := by
  classical
  have hH : 0 < m + S.auxDim := by omega
  have hr0 : 0 < (2 * t).choose 0 := by rw [Nat.choose_zero_right]; exact one_pos
  let Bs := (mixV B m f t hL h j (prepV B m f t hL h U)).2
  have hBs : ∀ k < nKeys B, Bs.look k (Tape.empty _) =
      mixFree B m f t (keyAt B k) j
        (srcImage B m f t h (keyAt B k) (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t 0 0 hL) U)) := by
    intro k hk
    simp only [Bs, mixV, prepV, Tape.look_tab, if_pos hk]
    rfl
  have hE := egress_side1 B m f t hL h 0 0 hf hH (leafBank B m f t h Bs) (leafBank_rect B m f t h Bs)
    price cap hw w 0 hr0 y
  dsimp only at hE
  unfold freeFinish
  dsimp only
  rw [hE, Finset.mul_sum]
  -- one egress leaf at a time
  rw [Finset.sum_congr rfl fun l hl => by
    exact leaf_value1 B m f t hL h hf hH U hU price cap hw j Bs hBs rp hc hcap w y l
      (Finset.mem_range.mp (Finset.mem_filter.mp hl).1) (Finset.mem_filter.mp hl).2]
  rw [Finset.sum_comm]
  -- each key sits at exactly one egress leaf
  trans ∑ σ ∈ (S.keyList B).toFinset, ∑ v : S.Label,
    ((B.freeMask σ v w : ℚ) : ℂ) * rowSum1 m f hL j U w y v
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    refine leaf_count B σ (List.mem_toFinset.mp hσ) w _ (fun _ => Iff.rfl) _ (fun _ => Iff.rfl) _
      fun hd => Finset.sum_eq_zero fun v _ => ?_
    rw [B.freeMask_rect, if_neg fun hc => hd hc.2.2.1, Rat.cast_zero, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, ← B.freeMask_sum hcov v w, Rat.cast_sum]
  congr 1
  refine Finset.sum_subset (fun σ hσ => ?_) (fun σ _ hσ => ?_)
  · obtain ⟨v', w', -, -, hs⟩ := mem_keyList B σ (List.mem_toFinset.mp hσ)
    exact mem_image.mpr ⟨(v', w'), mem_univ _, hs⟩
  · have h0 : B.freeMask σ v w = 0 := by
      by_contra hne
      exact hσ (List.mem_toFinset.mpr (freeMask_key B S.mem_labels_of_code σ v w hne))
    rw [h0, Rat.cast_zero]

end
end Cube.Edge


