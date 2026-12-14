-- Prove2me | Definitions.hex_5d.hex_87.Def_DSubmissionMultiscaleFreeValue2
-- name    : DSubmissionMultiscaleFreeValue2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:45:52.68618+00:00
-- url     : https://prove2.me/theorems/5d8782e1-1b41-502e-9926-4b626384b6a5
-- title:
--   D module Submission.Multiscale.FreeValue
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_0a.hex_e8.Def_DSubmissionMultiscaleFreeSides2
import Definitions.hex_04.hex_9a.Def_DSubmissionMultiscaleFreeRects2
import Definitions.hex_0b.hex_c1.Def_DSubmissionMultiscalePlanPair
import Definitions.hex_9c.hex_e2.Def_DSubmissionAdaptiveNativeMiddleLayer
import Definitions.hex_5d.hex_14.Def_DSubmissionAdaptiveNativeLinearCosetDifferenceRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_92.hex_a2.Def_DSubmissionAdaptiveNativePreparedGradeBoundaryRAM

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The value of the free part of a boundary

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

variable {S : Shape} (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

/-! ## The prepared bill computes the prepared image -/

section Prepared

open AdaptiveDFT.PreparedGradeBoundaryRAM

theorem steps_val {α : Type} (v : ℕ → α) (g : ℕ → α → Bill α) :
    ∀ n, (∀ j < n, (g j (v j)).val = v (j+1)) → (Bill.steps (v 0) g n).val = v n
  | 0, _ => rfl
  | n+1, hv => by
    show (g n (Bill.steps (v 0) g n).val).val = v (n+1)
    rw [steps_val v g n (fun j hj => hv j (by omega))]
    exact hv n (by omega)

theorem tab_val {α : Type} (len : ℕ) (z : α) (g : ℕ → Bill α) :
    (Bill.tab len z g).val = Tape.tab len fun i => (g i).val := by
  rw [← Tape.sow_tab len z]
  exact steps_val (fun j => Tape.sow len j z fun i => (i, (g i).val)) _ len (fun j _ => rfl)

/-- Without identity ranks, the prepared bill's value is the prepared image
(no validity of the pieces is needed for the value). -/
theorem prepared_val (P : PreparedGradeBoundaryRAM.Plan.T) (X : Data)
    (hR : P.2.1 = Tape.tab 0 fun _ => 0) :
    (Multiscale.BoundaryRAM.preparedBill h P X).val =
      PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 X := by
  rw [Multiscale.BoundaryRAM.preparedBill, PreparedGradeBoundaryRAM.execute, Code.run]
  simp only [parts, identityBank, zero, PreparedGradeBoundaryRAM.pieces, fst, snd, len, plans,
    args, Code.run, Bill.pay, Bill.pass, Bill.one, Bill.word, Atom.run]
  rw [tab_val, tab_val, (RectangleBankAccumulationRAM.accumulate_ok .left _ _ _ _ _).result]
  dsimp only
  rw [show (Tape.tab P.1.2 fun _ => (0:ℂ)) = MiddleIdentityBoundaryRAM.zeroRow P.1.2 from rfl,
    (MiddleIdentityBoundaryRAM.gatherBank_ok .left P.2.1 P.1.2 X 0
    (P.2.1.len + X.len + 2) (fun i hi => by rw [hR] at hi; simp [Tape.len_tab] at hi) le_rfl).result]
  rfl

end Prepared

/-! ## Algebra -/

theorem list_sum_filter {α β : Type*} [DecidableEq α] [AddCommMonoid β] :
    ∀ L : List α, L.Nodup → ∀ (p : α → Prop) {_dp : DecidablePred p} (g : α → β),
      ((L.filter fun a => decide (p a)).map g).sum = ∑ a ∈ L.toFinset, if p a then g a else 0
  | [], _, _, _, _ => by simp
  | a :: L, hn, p, _, g => by
    rw [List.nodup_cons] at hn
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hn.1), ← list_sum_filter L hn.2 p g]
    by_cases hp : p a <;> simp [hp]

theorem alg_out {ι κ : Type*} [Fintype ι] (K : Finset κ) (s : ℂ) (e : ι → ℂ)
    (P : κ → Prop) [DecidablePred P] (g : κ → ι → ℂ) :
    s * ∑ i, e i * ∑ k ∈ K, (if P k then g k i else 0) =
      ∑ k ∈ K, if P k then s * ∑ i, e i * g k i else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem alg_b {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ℂ) (e : ι → ℂ) (T : κ → ι → ℂ) :
    s * ∑ i, e i * ∑ k, T k i = ∑ k, s * ∑ i, e i * T k i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem alg_j {ι κ : Type*} [Fintype ι] [Fintype κ] (s c M : ℂ) (e : ι → ℂ)
    (A : κ → ι → ℂ) :
    s * ∑ i, e i * (c * M * ∑ k, A k i) = c * M * ∑ k, s * ∑ i, e i * A k i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem alg_x {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (s : ℂ) (e : ι → ℂ)
    (C : ι → κ → ℂ) (Q : κ → μ → ℂ) (s0 u : μ → ℂ) :
    s * ∑ i, e i * ∑ x, C i x * ∑ x0, Q x x0 * s0 x0 * u x0 =
      ∑ x0, ((∑ i, ∑ x, e i * C i x * Q x x0) * s * s0 x0) * u x0 := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ## One key -/

/-- The row of the target for one source label. -/
def rowSum (U : Data) (w : S.Label) (r : ℕ) (y : Addr S m f) (v : S.Label) : ℂ :=
  ∑ j : Fin m, if (rankTape t j.val src dst).look r 0 = 0 then 0 else
    ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle v w j y x *
      cell U (S.labelCode v) ((rankTape t j.val src dst).look r 0 - 1)
        ((bits _).loc (original m S.auxDim f x))

theorem leaf_cell (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (σ : S.Key) (hσ : σ ∈ S.keyList B) (v : S.Label) (hs : B.Src σ v)
    (rr : ℕ) (hrr : rr < (2 * t).choose src) (x : Bits (f * (2 * (m + S.auxDim)))) :
    cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
        (S.leafIndex B σ v) rr ((bits _).loc x) =
      ∑ x0 : Addr S m f, entry (S.pathPick B m 1 (S.keyStates σ) v 0 S.d) x (original m S.auxDim f x0) *
        sign (auxChirp x0) * cell U (S.labelCode v) rr ((bits _).loc (original m S.auxDim f x0)) := by
  have hmem := src_leaf B S.mem_labels_of_code σ hσ v hs
  obtain ⟨hlt, hnd⟩ : S.leafIndex B σ v < (S.level B (srcOK S B) S.d).length ∧
      (S.level B (srcOK S B) S.d).getD (S.leafIndex B σ v) (S.labelOf 0, []) = (v, S.keyStates σ) := by
    unfold leafIndex
    dsimp only
    rw [if_pos hmem]
    have hlt := List.idxOf_lt_length_of_mem hmem
    exact ⟨hlt, by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_idxOf hlt⟩
  have hv := leaves_value B m f t src dst hL h hf hH U hU price cap hw _ hlt rr hrr x
  dsimp only at hv
  rw [hv, hnd]

theorem pair_value (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w)
    (b : RectangleAction.Local (S.ell σ))
    (hk : B.Kernel σ (fun p => S.srcLabel B σ b p + w p)) (j : Fin m) (y x0 : Addr S m f) :
    (∑ y' : Bits (f * (2 * (m + S.auxDim))), ∑ x : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
      S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
      entry (S.pathPick B m 1 (S.keyStates σ) (S.srcLabel B σ b) 0 S.d) x (original m S.auxDim f x0)) *
      sign (auxChirp y) * sign (auxChirp x0) =
    (2 : ℂ) ^ ((S.auxDim + 1) * f) * (S.frames hL S.auxIndex).bundle (S.srcLabel B σ b) w j y x0 := by
  have hp := plan_pair B hL σ (keyList_valid B σ hσ) (keyList_letters B σ hσ) (S.srcLabel B σ b) w
    (S.cosetLabel_common B σ 0 b) hd.1 (kernel_red B σ _ w hk hd.2) hd.2 j _ _
    (fun k => S.pathPick_src B m σ (S.srcLabel B σ b) k) (fun k => S.pathPick_dst B m σ w k) y x0
  dsimp only at hp
  rw [← hp]
  simp only [freeCoeff, RectangleAction.coeff, Bool.false_eq_true, ↓reduceIte,
    S.dstLabel_localOf B σ hσ w hd]

theorem mask_eq (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w)
    (b : RectangleAction.Local (S.ell σ)) :
    S.maskOf B σ (S.localOf B σ w + b) = ((B.freeMask σ (S.srcLabel B σ b) w : ℚ) : ℂ) := by
  have hδ : S.diffLabel B σ (S.localOf B σ w + b) = fun p => S.srcLabel B σ b p + w p := by
    rw [add_comm, ← S.cosetLabel_add, S.dstLabel_localOf B σ hσ w hd]
  rw [B.freeMask_rect, maskOf, hδ]
  by_cases hk : B.Kernel σ (fun p => S.srcLabel B σ b p + w p)
  · have hs := S.srcLabel_src B σ hσ b
    rw [if_pos hk, if_pos ⟨keyList_valid B σ hσ, hs, hd, hk⟩, Rat.cast_neg]
  · rw [if_neg hk, if_neg (fun hc => hk hc.2.2.2), Rat.cast_zero]

theorem term_value (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w)
    (b : RectangleAction.Local (S.ell σ)) (r : ℕ) (y : Addr S m f) :
    sign (auxChirp y) * ∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
      (((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (S.localOf B σ w + b) *
        ∑ j : Fin m, if (rankTape t j.val src dst).look r 0 = 0 then 0 else
          ∑ x : Bits (f * (2 * (m + S.auxDim))),
            S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
              cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
                (S.leafIndex B σ (S.srcLabel B σ b)) ((rankTape t j.val src dst).look r 0 - 1)
                ((bits _).loc x)) =
    ((B.freeMask σ (S.srcLabel B σ b) w : ℚ) : ℂ) * rowSum m f t src dst hL U w r y (S.srcLabel B σ b) := by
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
  rw [alg_j]
  have hj : ∀ j : Fin m, sign (auxChirp y) * ∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
      (if (rankTape t j.val src dst).look r 0 = 0 then 0 else
          ∑ x : Bits (f * (2 * (m + S.auxDim))),
            S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
              cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
                (S.leafIndex B σ (S.srcLabel B σ b)) ((rankTape t j.val src dst).look r 0 - 1)
                ((bits _).loc x)) =
      (2 : ℂ) ^ ((S.auxDim + 1) * f) * (if (rankTape t j.val src dst).look r 0 = 0 then 0 else
        ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle (S.srcLabel B σ b) w j y x *
          cell U (S.labelCode (S.srcLabel B σ b)) ((rankTape t j.val src dst).look r 0 - 1)
            ((bits _).loc (original m S.auxDim f x))) := by
    intro j
    by_cases hz : (rankTape t j.val src dst).look r 0 = 0
    · simp [hz]
    simp only [hz, ↓reduceIte]
    have hrr : (rankTape t j.val src dst).look r 0 - 1 < (2 * t).choose src := by
      have := rankTape_le t src dst j.val r
      omega
    simp only [leaf_cell B m f t src dst hL h hf hH U hU price cap hw σ hσ _ hs _ hrr]
    rw [alg_x]
    simp only [pair_value B m f hL σ hσ w hd b hk j y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum, rowSum]
  generalize (2 : ℂ) ^ ((S.auxDim + 1) * f) = c at hc0 ⊢
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel_left₀ hc0]

theorem reindex (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (F : S.Label → ℂ) :
    ∑ b : RectangleAction.Local (S.ell σ), ((B.freeMask σ (S.srcLabel B σ b) w : ℚ) : ℂ) *
      F (S.srcLabel B σ b) = ∑ v : S.Label, ((B.freeMask σ v w : ℚ) : ℂ) * F v := by
  classical
  have hinj : Function.Injective (S.srcLabel B σ) := S.cosetLabel_injective B σ 0
  rw [← Finset.sum_image (f := fun v => ((B.freeMask σ v w : ℚ) : ℂ) * F v)
    (by intro b1 _ b2 _ h12; exact hinj h12)]
  refine Finset.sum_subset (subset_univ _) fun v _ hv => ?_
  have h0 : B.freeMask σ v w = 0 := by
    rw [B.freeMask_rect]
    refine if_neg fun hc => hv ?_
    exact mem_image.mpr ⟨S.localOf B σ v, mem_univ _, S.srcLabel_localOf B σ hσ v hc.2.1⟩
  simp [h0]

theorem key_value (hf : 0 < f) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label) (hd : B.Dst σ w) (r : ℕ) (y : Addr S m f) :
    sign (auxChirp y) * (∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 (S.keyStates σ) w 0 S.d) (original m S.auxDim f y) y' *
      ∑ b : RectangleAction.Local (S.ell σ),
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ * S.maskOf B σ (S.localOf B σ w + b) *
        ∑ j : Fin m, if (rankTape t j.val src dst).look r 0 = 0 then 0 else
          ∑ x : Bits (f * (2 * (m + S.auxDim))),
            S.freeCoeff B m f σ j b (S.localOf B σ w) y' x *
              cell (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
                (S.leafIndex B σ (S.srcLabel B σ b)) ((rankTape t j.val src dst).look r 0 - 1)
                ((bits _).loc x)) =
    ∑ v : S.Label, ((B.freeMask σ v w : ℚ) : ℂ) * rowSum m f t src dst hL U w r y v := by
  rw [alg_b]
  rw [Finset.sum_congr rfl fun b _ =>
    term_value B m f t src dst hL h hf hH U hU price cap hw σ hσ w hd b r y]
  exact reindex B σ hσ w _

open Classical in
theorem leaf_value (hf : 0 < f) (hm : 0 < m) (hH : 0 < m + S.auxDim) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (hrun : FreePiecesRun B m f t src dst h
      (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U))
    (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose src + S.ell σ + 5 ≤ cap)
    (hsrc : src ≤ 2 * t) (hdst : dst ≤ 2 * t)
    (w : S.Label) (r : ℕ) (hr : r < (2 * t).choose dst) (y : Addr S m f)
    (l : ℕ) (hl : l < (S.level B (dstOK S B) S.d).length)
    (hlw : ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).1 = w) :
    sign (auxChirp y) * ∑ y' : Bits (f * (2 * (m + S.auxDim))),
      entry (S.pathPick B m 0 ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).2 w 0 S.d)
        (original m S.auxDim f y) y' *
      cell (PreparedGradeBoundaryRAM.image h (S.freePrepared B m f t src dst).1.1
        (S.freePrepared B m f t src dst).1.2 (S.freePrepared B m f t src dst).2.1
        (S.freePrepared B m f t src dst).2.2.1 (S.freePrepared B m f t src dst).2.2.2
        (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)) l r ((bits _).loc y') =
    ∑ σ ∈ (S.keyList B).toFinset,
      if S.keyStates σ = ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).2 ∧ B.Dst σ w then
        ∑ v : S.Label, ((B.freeMask σ v w : ℚ) : ℂ) * rowSum m f t src dst hL U w r y v else 0 := by
  have hv := fun y' => free_rects_value B m f t src dst h hf hm _ hrun rp cap hc hcap hsrc hdst
    l hl r hr y'
  dsimp only at hv
  simp only [hv, hlw, list_sum_filter _ (keyList_nodup B)]
  rw [alg_out]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  split_ifs with hp
  · obtain ⟨hks, hd⟩ := hp
    rw [← hks]
    exact key_value B m f t src dst hL h hf hH U hU price cap hw σ (List.mem_toFinset.mp hσ) w hd r y
  · rfl

theorem leaf_count (σ : S.Key) (hσ : σ ∈ S.keyList B) (w : S.Label)
    (q : ℕ → Prop) {dq : DecidablePred q}
    (hq : ∀ l, q l ↔ ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).1 = w)
    (P : ℕ → Prop) {dP : DecidablePred P}
    (hP : ∀ l, P l ↔
      S.keyStates σ = ((S.level B (dstOK S B) S.d).getD l (S.labelOf 0, [])).2 ∧ B.Dst σ w)
    (H : ℂ) (hH : ¬ B.Dst σ w → H = 0) :
    ∑ l ∈ (range (S.level B (dstOK S B) S.d).length).filter q, (if P l then H else 0) = H := by
  by_cases hd : B.Dst σ w
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (dst_leaf B S.mem_labels_of_code σ hσ w hd)
    have hgi : (S.level B (dstOK S B) S.d).getD i (S.labelOf 0, []) = (w, S.keyStates σ) := by
      rw [List.getD_eq_getElem _ _ hi, hget]
    rw [Finset.sum_eq_single_of_mem i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, (hq i).mpr (by rw [hgi])⟩),
      if_pos ((hP i).mpr ⟨by rw [hgi], hd⟩)]
    intro l hl hne
    refine if_neg fun hp => hne ?_
    obtain ⟨hl, hlw⟩ := Finset.mem_filter.mp hl
    have hl := Finset.mem_range.mp hl
    have hgl : (S.level B (dstOK S B) S.d).getD l (S.labelOf 0, []) = (w, S.keyStates σ) :=
      Prod.ext ((hq l).mp hlw) ((hP l).mp hp).1.symm
    rw [List.getD_eq_getElem _ _ hl] at hgl
    rw [List.getD_eq_getElem _ _ hi] at hgi
    exact (List.Nodup.getElem_inj_iff (S.level_nodup B (dstOK S B) S.d)).mp (hgl.trans hgi.symm)
  · rw [hH hd]
    simp

/-! ## All keys -/

theorem free_value (hf : 0 < f) (hm : 0 < m) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (hcov : ∀ v w : S.Label, Odd (S.diff v w).card → B.Covered v w)
    (hsrc : src ≤ 2 * t) (hdst : dst ≤ 2 * t)
    (price : ℕ → ℕ → ℕ) (cap : ℕ) (hw : TreeWidths B m f h price cap)
    (hrun : FreePiecesRun B m f t src dst h
      (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U))
    (rp : ℕ)
    (hc : ∀ σ ∈ S.keyList B, RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hsOf σ)) rp cap ∧
      RectangleCallbackLedgerRAM.AtWidth h (f * (2 * S.hdOf σ)) rp cap)
    (hcap : ∀ σ ∈ S.keyList B, 2 ^ S.ell σ + 2 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) +
      2 ^ (f * (2 * (m + S.auxDim))) * 2 ^ S.ell σ + (2 * t).choose src + S.ell σ + 5 ≤ cap)
    (w : S.Label) (r : ℕ) (hr : r < (2 * t).choose dst) (y : Addr S m f) :
    let z (j : Fin m) := (rankTape t j.val src dst).look r 0
    cell (Multiscale.BoundaryRAM.freeOut h (S.boundaryPlan B m f t src dst hL) U) (S.labelCode w) r
        ((bits _).loc (original m S.auxDim f y)) =
      ∑ v : S.Label, ((S.freeTarget v w : ℚ) : ℂ) * ∑ j : Fin m, if z j = 0 then 0 else
        ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle v w j y x *
          cell U (S.labelCode v) (z j - 1) ((bits _).loc (original m S.auxDim f x)) := by
  intro z
  classical
  have hH : 0 < m + S.auxDim := by omega
  change _ = ∑ v : S.Label, ((S.freeTarget v w : ℚ) : ℂ) * rowSum m f t src dst hL U w r y v
  have hE := egress_side B m f t src dst hL h hf hH U price cap hw w r hr y
  dsimp only at hE
  have hE0 : Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U 0 =
      PreparedGradeBoundaryRAM.image h (S.freePrepared B m f t src dst).1.1
        (S.freePrepared B m f t src dst).1.2 (S.freePrepared B m f t src dst).2.1
        (S.freePrepared B m f t src dst).2.2.1 (S.freePrepared B m f t src dst).2.2.2
        (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U) :=
    prepared_val h (S.freePrepared B m f t src dst) _ rfl
  rw [hE, hE0, Finset.mul_sum]
  -- one egress leaf at a time
  rw [Finset.sum_congr rfl fun l hl => by
    exact leaf_value B m f t src dst hL h hf hm hH U hU price cap hw hrun rp hc hcap hsrc hdst w r hr y l
      (Finset.mem_range.mp (Finset.mem_filter.mp hl).1) (Finset.mem_filter.mp hl).2]
  rw [Finset.sum_comm]
  -- each key sits at exactly one egress leaf
  trans ∑ σ ∈ (S.keyList B).toFinset, ∑ v : S.Label,
    ((B.freeMask σ v w : ℚ) : ℂ) * rowSum m f t src dst hL U w r y v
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
end Multiscale.Shape


