-- Prove2me | Definitions.hex_e7.hex_2c.Def_DSubmissionCubeEdgeRAMFin
-- name    : DSubmissionCubeEdgeRAMFin
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:07:59.212984+00:00
-- url     : https://prove2.me/theorems/e72c18b3-5937-538b-b13d-832305560a81
-- title:
--   D module Submission.Cube.EdgeRAMFin
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_88.hex_55.Def_DSubmissionCubeEdgeRAMMix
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

/-! # Stage RAM of one cube edge: the destination side `fin`

`fin : (plan, (row, (C, [B_σ]))) ↦ row + (freeFinish [B_σ] + C)` (`Cube.Edge.finV`):
1. per key, the free destination endpoint phase (`FreeRectangleEndpointsRAM.phase true`)
   on `B_σ`;
2. their accumulation into the egress leaves (`RectangleBankAccumulationRAM.accumulate`
   with the free directory of the boundary plan, on the empty bank);
3. the egress loop (`BoundaryRAM.egressBank` with this leaf bank as its initial bank);
4. the final chirp (`BoundaryRAM.phaseOn`);
5. two injections: the pending charged row, then the old row.

Stage proofs: the endpoint half of `Multiscale.Shape.free_piece_ok`,
`egress_level_ok`/`egress_fold_ok` (which take an arbitrary bank of the right shape) and
`root_ok` (at `src = dst = 0` the final chirp is the root chirp).

`fin_ok`: on the edge plan, a row-shaped `row` and an accumulator of `AccShape`, `fin`
is OK with value `finV row u`, ordinary work `finWork` and the callbacks `dstCalls`
(destination endpoint calls of every key, then the egress tree calls). -/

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

abbrev FinIn := p Edge.Plan (p (Bank .left) Edge.Acc)

/-- The free prepared plan of the boundary plan. -/
def rectsF : Program FinIn PreparedGradeBoundaryRAM.Plan := fstP (sndP (fstP (fstP (.atom .fst))))

/-- The destination endpoint plan of key slot `k`. -/
def dstEnd : Program (p FinIn w) FreeRectangleBoundaryRAM.EndpointPlan :=
  sndP (sndP (sndP (sndP (getP (sndP (sndP (sndP (Code.comp (.atom .fst) rectsF)))) (.atom .snd)))))

/-- The pending free sum of key slot `k`. -/
def accK : Program (p FinIn w) (Bank .left) := getP (sndP (sndP (sndP (.atom .fst)))) (.atom .snd)

def dstKey : Program (p FinIn w) (Bank .left) :=
  (Code.fork (fstP dstEnd) (Code.fork (sndP dstEnd) accK)).comp (FreeRectangleEndpointsRAM.phase true)

/-- The destination endpoint images of all keys. -/
def dstTab : Program FinIn (a (Bank .left)) := .tab (lenP (sndP (sndP (sndP rectsF)))) dstKey

/-- The egress leaf bank: the endpoint images accumulated by the free directory. -/
def leafP : Program FinIn (Bank .left) :=
  (Code.fork (fstP rectsF) (Code.fork (fstP (sndP (sndP rectsF))) (Code.fork dstTab BoundaryRAM.emptyBank))).comp
    (.importClosed (RectangleBankAccumulationRAM.accumulate .left))

def egressPart : Program FinIn BoundaryRAM.Egress := sndP (sndP (fstP (fstP (.atom .fst))))

def levelF : Program (p FinIn (p w (Bank .left))) (p BoundaryRAM.Level BoundaryRAM.Fold) :=
  getP (fstP (Code.comp (.atom .fst) egressPart)) (fstP (.atom .snd))

/-- The egress levels from the leaf bank. -/
def egressLoop : Program FinIn (Bank .left) :=
  .loop (lenP (fstP egressPart)) leafP
    (BoundaryRAM.foldOn (sndP levelF) (BoundaryRAM.levelOn (fstP levelF) (sndP (.atom .snd))))

/-- The free destination side: egress, then the final chirp. -/
def freeP : Program FinIn (Bank .left) := BoundaryRAM.phaseOn (sndP egressPart) egressLoop

/-- The destination side: free part plus the pending charged row. -/
def finishP : Program FinIn (Bank .left) :=
  (Code.fork (.atom .cone) (Code.fork freeP (fstP (sndP (.atom .snd))))).comp
    (.importClosed (MiddleGradeInjectionRAM.inject .left))

/-- **fin**: `(plan, (row, u)) ↦ row + finishV u`. -/
def fin : Program FinIn (Bank .left) :=
  (Code.fork (.atom .cone) (Code.fork (fstP (.atom .snd)) finishP)).comp
    (.importClosed (MiddleGradeInjectionRAM.inject .left))

/-! ## Callbacks and work -/

/-- The destination endpoint calls of every key (`R = 1`). -/
def dstEndCalls : List ℕ :=
  (S.keyList B).flatMap fun σ =>
    List.replicate (2 ^ S.ell σ * (2 * t).choose 0 *
      FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f) (f * (2 * S.hdOf σ))

/-- **Callbacks of `fin`**: the destination endpoints, then the egress tree. -/
def dstCalls : List ℕ := dstEndCalls B m f t ++ egressCallbacks B m f t 0

/-- One destination endpoint phase, without callbacks. -/
def dstEndWork (σ : S.Key) : ℕ :=
  2 ^ S.ell σ * ((2 * t).choose 0 * FreeRectangleEndpointsRAM.rowWork (Vol S m f) (m + S.auxDim) + 68) + 150

/-- The egress loop, the accumulation into its leaves and the final chirp, without callbacks. -/
def egressWork : ℕ :=
  350 * ((2 * t).choose 0 + 1) * (Vol S m f + 1) *
      ((S.level B (dstOK S B) S.d).length + incidenceCount (S.freeDirectory B) + 1) +
    ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0) +
      foldWork B m f t 0 i + 130) +
    chirpWork (S := S) m f ((2 * t).choose 0)

/-- **Ordinary work of `fin`**. -/
def finWork : ℕ :=
  ((S.keyList B).map fun σ => dstEndWork m f t σ).sum + egressWork B m f t +
    2 * (150 * (2 ^ S.labelBits + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1)) + 4 * Edge.nKeys B + 400

/-! ## Stage proofs -/

theorem rectsF_ok (x : FinIn.T) (cap : ℕ) :
    ((rectsF : Program FinIn _).run h x).OK x.1.1.1.2.1 9 cap :=
  fst_ok (snd_ok (fst_ok (fst_ok (afst_ok (h := h) x cap))))

theorem dstKey_ok (hm0 : 0 < m) (row : Data) (u : Edge.Acc.T) (hu : Edge.AccShape B m f t u)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ v ∈ dstEndCalls B m f t, AtWidth h v (pr v) cap) (k : ℕ) (hk : k < Edge.nKeys B) :
    (dstKey.run h ((Edge.plan B m f t hL, (row, u)), k)).OK
      (Edge.dstImage B m f t h (Edge.keyAt B k) (u.2.look k (Tape.empty _)))
      (dstEndWork m f t (Edge.keyAt B k) +
        price pr (List.replicate (2 ^ S.ell (Edge.keyAt B k) * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf (Edge.keyAt B k)) f)
          (f * (2 * S.hdOf (Edge.keyAt B k))))) cap := by
  set σ := Edge.keyAt B k with hσdef
  have hσ : σ ∈ S.keyList B := keyAt_mem B k hk
  let x : FinIn.T := (Edge.plan B m f t hL, (row, u))
  let y : (p FinIn w).T := (x, k)
  have hpl : (S.freePrepared B m f t 0 0).2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank =
      (1, ChargedRectangleBoundaryRAM.Plan.blank, S.freePlan B m f t 0 0 σ) :=
    Edge.plan_piece B m f t hL k hk
  have he : ((dstEnd : Program (p FinIn w) _).run h y).OK (S.freePlan B m f t 0 0 σ).2.2 40 cap := by
    have := get_ok (snd_ok (snd_ok (snd_ok (up_ok (u := Ty.w) (x := y) (rectsF_ok h x cap)))))
      (asnd_ok (h := h) (s := FinIn) (t := Ty.w) y cap)
    have := snd_ok (snd_ok (snd_ok (snd_ok this)))
    rw [show x.1.1.1.2.1 = S.freePrepared B m f t 0 0 from rfl, hpl] at this
    exact this.mono (by norm_num) le_rfl
  have hA : ((accK : Program (p FinIn w) _).run h y).OK (u.2.look k (Tape.empty _)) 11 cap :=
    (get_ok (snd_ok (snd_ok (snd_ok (afst_ok (h := h) y cap)))) (asnd_ok (h := h) y cap)).mono
      (by norm_num) le_rfl
  have hin := fork_ok (fst_ok he) (fork_ok (snd_ok he) hA)
  have hH : 0 < m + S.auxDim := by omega
  have hdB : m + S.hdOf σ ≤ m + S.auxDim := by have := hdOf_le σ (S := S); omega
  have hkc := key_cap0 B m f t σ hσ cap hcap
  have hDlen : (S.freePlan B m f t 0 0 σ).2.2.2.len = 2 ^ S.ell σ := rfl
  have hw : 0 < (S.freePlan B m f t 0 0 σ).2.2.2.len * (2 * t).choose 0 *
      FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f →
      AtWidth h (f * (2 * S.hdOf σ)) (pr (f * (2 * S.hdOf σ))) cap := by
    intro hpos
    apply hcall
    refine List.mem_flatMap.mpr ⟨σ, hσ, List.mem_replicate.mpr ⟨?_, rfl⟩⟩
    rw [hDlen] at hpos
    omega
  have hside := RectangleCallbackLedgerRAM.Free.side true h (m + S.auxDim) m (S.hdOf σ) f
    ((2 * t).choose 0) ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).2.2.2
    (u.2.look k (Tape.empty _)) (pr (f * (2 * S.hdOf σ))) cap hH hdB hw
  have hph := FreeRectangleEndpointsRAM.phase_ok true h (m + S.auxDim) m (S.hdOf σ) f
    ((2 * t).choose 0) (2 ^ S.ell σ) (Vol S m f) cap
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).2.2.2 (u.2.look k (Tape.empty _))
    hH hdB rfl (hu.2.2 k hk)
    (by
      intro e he
      rw [hDlen] at he
      simp only [Multiscale.Shape.freePlan, FreeRectangleBoundaryRAM.plan,
        FreeRectangleEndpointsRAM.indexAt, FreeRectangleEndpointsRAM.mapAt, Tape.look_tab, he, ↓reduceIte]
      exact ⟨trivial, (S.chartOf m f _).length⟩)
    (by
      rw [hDlen]; unfold Vol at hkc ⊢
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hkc ⊢
      generalize (2 : ℕ) ^ S.ell σ = E at hkc ⊢
      omega) hside.1
  have hrun := comp_ok hin hph
  unfold dstKey
  refine hrun.mono ?_ le_rfl
  rw [price_replicate]
  have hb := hside.2
  rw [hDlen] at hb ⊢
  unfold dstEndWork
  generalize FreeRectangleEndpointsRAM.childBills true h (m + S.auxDim) m (S.hdOf σ) f ((2 * t).choose 0)
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).2.2.2 (u.2.look k (Tape.empty _)) = CB at hb ⊢
  generalize (2 : ℕ) ^ S.ell σ * (2 * t).choose 0 *
    FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f * pr (f * (2 * S.hdOf σ)) = PB at hb ⊢
  generalize (2 : ℕ) ^ S.ell σ * ((2 * t).choose 0 * FreeRectangleEndpointsRAM.rowWork (Vol S m f) (m + S.auxDim) + 68) = OW
  omega

theorem capN (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap) : Edge.nKeys B ≤ cap := by
  have hc' := hcap
  unfold boundaryCap at hc'; dsimp only at hc'; unfold Edge.nKeys
  generalize (2 : ℕ) ^ S.labelBits = A at hc'
  generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc'
  omega

/-- The egress leaf bank. -/
theorem leafP_ok (hm0 : 0 < m) (row : Data) (u : Edge.Acc.T) (hu : Edge.AccShape B m f t u)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ v ∈ dstEndCalls B m f t, AtWidth h v (pr v) cap) :
    (leafP.run h (Edge.plan B m f t hL, (row, u))).OK (Edge.leafBank B m f t h u.2)
      (((S.keyList B).map fun σ => dstEndWork m f t σ).sum + price pr (dstEndCalls B m f t) +
        4 * Edge.nKeys B + 350 * ((2 * t).choose 0 + 1) * (Vol S m f + 1) *
          ((S.level B (dstOK S B) S.d).length + incidenceCount (S.freeDirectory B) + 1) + 100) cap := by
  let x : FinIn.T := (Edge.plan B m f t hL, (row, u))
  have hR := rectsF_ok h x cap
  have hN := capN B m f t cap hcap
  have hn : ((lenP (sndP (sndP (sndP rectsF))) : Program FinIn w).run h x).OK (Edge.nKeys B) 17 cap :=
    len_ok (snd_ok (snd_ok (snd_ok hR))) hN
  have hT := tab_ok' (h := h) (body := dstKey) (x := x)
    (v := fun k => Edge.dstImage B m f t h (Edge.keyAt B k) (u.2.look k (Tape.empty _)))
    (fun k => dstEndWork m f t (Edge.keyAt B k) +
        price pr (List.replicate (2 ^ S.ell (Edge.keyAt B k) * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf (Edge.keyAt B k)) f)
          (f * (2 * S.hdOf (Edge.keyAt B k)))))
    hn hN (fun k hk => dstKey_ok B m f t hL h hm0 row u hu pr cap hcap hcall k hk)
  have hc := hcap
  unfold boundaryCap at hc; dsimp only at hc
  have hlc : (S.level B (dstOK S B) S.d).length ≤
      ∑ i ∈ range (S.d + 1), ((S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length) :=
    le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun i => (S.level B (srcOK S B) i).length +
        (S.level B (dstOK S B) i).length) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))
  have hacc := (RectangleBankAccumulationRAM.accumulate_ok .left ((2 * t).choose 0) (Vol S m f)
    (S.freeDirectory B)
    (Tape.tab (Edge.nKeys B) fun k => Edge.dstImage B m f t h (Edge.keyAt B k) (u.2.look k (Tape.empty _)))
    BoundaryRAM.emptyVal).mono le_rfl (by
      show _ + _ + (S.level B (dstOK S B) S.d).length + _ + 4 ≤ cap
      unfold Vol
      generalize (2 : ℕ) ^ S.labelBits = A at hc
      generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
      omega)
  have hin := fork_ok (fst_ok hR) (fork_ok (fst_ok (snd_ok (snd_ok hR)))
    (fork_ok hT (BoundaryRAM.emptyBank_ok h x cap)))
  have hrun := comp_ok hin (import_ok (h := h) hacc)
  unfold leafP
  refine hrun.mono ?_ le_rfl
  rw [show (S.freeDirectory B).len = (S.level B (dstOK S B) S.d).length from rfl]
  rw [Finset.sum_congr rfl (fun k _ => (Nat.add_assoc _ _ 3).trans (by
      rw [Nat.add_comm (price _ _) 3, ← Nat.add_assoc])), Finset.sum_add_distrib]
  rw [sum_keys B (fun σ => dstEndWork m f t σ + 3),
    sum_keys B (fun σ => price pr (List.replicate (2 ^ S.ell σ * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f) (f * (2 * S.hdOf σ))))]
  unfold dstEndCalls
  rw [price_flatMap]
  have e3 : ((S.keyList B).map fun σ => dstEndWork m f t σ + 3).sum =
      ((S.keyList B).map fun σ => dstEndWork m f t σ).sum + 3 * Edge.nKeys B := by
    unfold Edge.nKeys
    induction (S.keyList B) with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [e3]
  generalize ((S.keyList B).map fun σ => dstEndWork m f t σ).sum = SW
  generalize ((S.keyList B).map fun σ => price pr (List.replicate (2 ^ S.ell σ * (2 * t).choose 0 *
          FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f) (f * (2 * S.hdOf σ)))).sum = SP
  generalize 350 * ((2 * t).choose 0 + 1) * (Vol S m f + 1) *
      ((S.level B (dstOK S B) S.d).length + incidenceCount (S.freeDirectory B) + 1) = AW
  omega

theorem level_zero_len (ok : ℕ → BState → S.Label → Bool) :
    (S.level B ok 0).length = 2 ^ S.labelBits := by
  simp [level, labels]

/-- The egress loop from the leaf bank, then the final chirp. -/
theorem freeP_ok (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m) (row : Data) (u : Edge.Acc.T)
    (hu : Edge.AccShape B m f t u)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ v ∈ dstCalls B m f t, AtWidth h v (pr v) cap) :
    (freeP.run h (Edge.plan B m f t hL, (row, u))).OK (Edge.freeFinish B m f t hL h u.2)
      (((S.keyList B).map fun σ => dstEndWork m f t σ).sum + egressWork B m f t +
        price pr (dstCalls B m f t) + 4 * Edge.nKeys B + 200) cap ∧
      Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) (Edge.freeFinish B m f t hL h u.2) := by
  have hS := setup0 m f t hf hm hm0 (S := S)
  let bp := S.boundaryPlan B m f t 0 0 hL
  let x : FinIn.T := (Edge.plan B m f t hL, (row, u))
  let X0 := Edge.leafBank B m f t h u.2
  let v : ℕ → Data := Edge.egressFrom h bp X0
  have hlen : bp.1.2.2.1.len = S.d := Tape.len_tab _ _
  have hc := hcap
  unfold boundaryCap at hc; dsimp only at hc
  have hd : S.d ≤ cap := by
    generalize (2 : ℕ) ^ S.labelBits = A at hc
    generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc
    omega
  have hcall' : ∀ i < S.d, ∀ w ∈ treeCallbacks f ((2 * t).choose 0) (S.egressLevel B m (S.d - 1 - i)),
      AtWidth h w (pr w) cap := fun i hi w hw =>
    hcall w (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hw⟩))
  have hrect : ∀ i ≤ S.d, Rectangular (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0)
      (Vol S m f) (v i) := by
    intro i hi
    cases i with
    | zero =>
      rw [Nat.sub_zero]
      exact Edge.leafBank_rect B m f t h u.2
    | succ i =>
      have := (egress_fold_ok B m f t 0 0 hL hS
        (BoundaryRAM.levelBill h (BoundaryRAM.egressLevel bp i).1 (v i)).val cap hcap i (by omega)).2
      rw [show S.d - (i + 1) = S.d - 1 - i by omega]
      exact this
  have hleaf := leafP_ok B m f t hL h hm0 row u hu pr cap hcap
    (fun w hw => hcall w (List.mem_append_left _ hw))
  have hEg : ((egressPart : Program FinIn _).run h x).OK bp.1.2.2 9 cap :=
    snd_ok (snd_ok (fst_ok (fst_ok (afst_ok (h := h) x cap))))
  have hn : ((lenP (fstP egressPart) : Program FinIn w).run h x).OK bp.1.2.2.1.len 13 cap :=
    len_ok (fst_ok hEg) (by rw [hlen]; exact hd)
  have hloop := loop_ok' (h := h) (x := x) (v := v)
    (body := BoundaryRAM.foldOn (sndP levelF) (BoundaryRAM.levelOn (fstP levelF) (sndP (.atom .snd))))
    (fun i => treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0) +
        price pr (treeCallbacks f ((2 * t).choose 0) (S.egressLevel B m (S.d - 1 - i))) +
        foldWork B m f t 0 i + 120)
    hn hleaf (by rw [hlen]; exact hd) (by
      intro i hi
      rw [hlen] at hi
      let z : (p FinIn (p w (Bank .left))).T := (x, (i, v i))
      have hlv : ((levelF : Program (p FinIn (p w (Bank .left))) _).run h z).OK
          (BoundaryRAM.egressLevel bp i) 19 cap :=
        (get_ok (fst_ok (up_ok (x := z) hEg)) (fst_ok (asnd_ok (h := h) z cap))).mono (by norm_num) le_rfl
      have hz : ((sndP (.atom .snd) : Program (p FinIn (p w (Bank .left))) (Bank .left)).run h z).OK
          (v i) 3 cap := snd_ok (asnd_ok (h := h) z cap)
      have hlb := (egress_level_ok B m f t 0 0 hL h hS (v i) pr cap hcap i hi (hrect i hi.le)
        (hcall' i hi)).1
      have hlev := BoundaryRAM.levelOn_ok h (fst_ok hlv) hz hlb
      have hfold : (BoundaryRAM.foldBill (BoundaryRAM.egressLevel bp i).2
          (BoundaryRAM.levelBill h (BoundaryRAM.egressLevel bp i).1 (v i)).val).OK (v (i + 1))
          (foldWork B m f t 0 i) cap :=
        (egress_fold_ok B m f t 0 0 hL hS _ cap hcap i hi).1
      have h1 : 1 ≤ cap := by omega
      exact (BoundaryRAM.foldOn_ok h (snd_ok hlv) hlev hfold h1).mono (by omega) le_rfl)
  have hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) (v bp.1.2.2.1.len) := by
    have := hrect S.d le_rfl
    rw [Nat.sub_self, level_zero_len] at this
    rw [hlen]; exact this
  have hR := root_ok B m f t 0 0 hL h hS (v bp.1.2.2.1.len) hU cap hcap
  have hFinal : (BoundaryRAM.phaseBill h bp.1.2.2.2 (v bp.1.2.2.1.len)).OK
      (Edge.freeFinish B m f t hL h u.2) (chirpWork (S := S) m f ((2 * t).choose 0)) cap := hR.1
  have hrun := BoundaryRAM.phaseOn_ok h (snd_ok hEg) hloop hFinal
  refine ⟨?_, ?_⟩
  · unfold freeP
    refine hrun.mono ?_ le_rfl
    rw [hlen]
    unfold egressWork dstCalls egressCallbacks
    rw [price_append, price_flatMap_range]
    have e : ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0) +
          price pr (treeCallbacks f ((2 * t).choose 0) (S.egressLevel B m (S.d - 1 - i))) +
          foldWork B m f t 0 i + 120 + 1) ≤
        ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0) +
          foldWork B m f t 0 i + 130) +
          ∑ i ∈ range S.d, price pr (treeCallbacks f ((2 * t).choose 0) (S.egressLevel B m (S.d - 1 - i))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by omega
    generalize ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0) +
          price pr (treeCallbacks f ((2 * t).choose 0) (S.egressLevel B m (S.d - 1 - i))) +
          foldWork B m f t 0 i + 120 + 1) = L1 at e ⊢
    generalize ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose 0) +
          foldWork B m f t 0 i + 130) = L2 at e ⊢
    generalize ∑ i ∈ range S.d, price pr (treeCallbacks f ((2 * t).choose 0) (S.egressLevel B m (S.d - 1 - i))) = L3 at e ⊢
    generalize ((S.keyList B).map fun σ => dstEndWork m f t σ).sum = SW
    generalize 350 * ((2 * t).choose 0 + 1) * (Vol S m f + 1) *
      ((S.level B (dstOK S B) S.d).length + incidenceCount (S.freeDirectory B) + 1) = AW
    generalize price pr (dstEndCalls B m f t) = DP
    generalize chirpWork (S := S) m f ((2 * t).choose 0) = CW
    omega
  · have := hR.2
    rw [level_zero_len] at this
    exact this

theorem fin_ok (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m) (row : Data)
    (hrow : Rectangular (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) row)
    (u : Edge.Acc.T) (hu : Edge.AccShape B m f t u)
    (pr : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t 0 0 ≤ cap)
    (hcall : ∀ v ∈ dstCalls B m f t, AtWidth h v (pr v) cap) :
    (fin.run h (Edge.plan B m f t hL, (row, u))).OK (Edge.finV B m f t hL h row u)
      (finWork B m f t + price pr (dstCalls B m f t)) cap := by
  let x : FinIn.T := (Edge.plan B m f t hL, (row, u))
  have hF := freeP_ok B m f t hL h hf hm hm0 row u hu pr cap hcap hcall
  have hc := hcap
  unfold boundaryCap at hc; dsimp only at hc
  have hWRV : 2 ^ S.labelBits + (2 * t).choose 0 + Vol S m f ≤ cap := by
    unfold Vol
    generalize (2 : ℕ) ^ S.labelBits = A at hc ⊢
    generalize (2 : ℕ) ^ (f * (2 * (m + S.auxDim))) = V at hc ⊢
    omega
  have hi1 := MiddleGradeInjectionRAM.inject_ok .left 1 (Edge.freeFinish B m f t hL h u.2) u.1
    (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) cap hF.2 hWRV
  have hfin := comp_ok (fork_ok (acone_ok (h := h) x cap) (fork_ok hF.1
    (fst_ok (snd_ok (asnd_ok (h := h) x cap))))) (import_ok (h := h) hi1)
  have hi2 := MiddleGradeInjectionRAM.inject_ok .left 1 row (Edge.finishV B m f t hL h u)
    (2 ^ S.labelBits) ((2 * t).choose 0) (Vol S m f) cap hrow hWRV
  have hall := comp_ok (fork_ok (acone_ok (h := h) x cap) (fork_ok (fst_ok (asnd_ok (h := h) x cap))
    (show ((finishP : Program FinIn _).run h x).OK (Edge.finishV B m f t hL h u) _ cap from hfin)))
    (import_ok (h := h) hi2)
  unfold fin
  refine hall.mono ?_ le_rfl
  unfold finWork
  generalize ((S.keyList B).map fun σ => dstEndWork m f t σ).sum = SW
  generalize egressWork B m f t = EW
  generalize price pr (dstCalls B m f t) = DP
  generalize 150 * (2 ^ S.labelBits + 1) * ((2 * t).choose 0 + 1) * (Vol S m f + 1) = IW
  omega

end
end Cube.EdgeRAM


