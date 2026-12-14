-- Prove2me | Definitions.hex_49.hex_c9.Def_DSubmissionMultiscaleBoundaryOK
-- name    : DSubmissionMultiscaleBoundaryOK
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:31:35.622747+00:00
-- url     : https://prove2.me/theorems/49c99ce8-754a-56bf-aa14-c8ffcb771f2e
-- title:
--   D module Submission.Multiscale.BoundaryOK
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_cf.hex_74.Def_DSubmissionMultiscaleBoundaryExecTrees2
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
import Definitions.hex_72.hex_e4.Def_DSubmissionMultiscaleBoundaryExecCharged
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_66.hex_83.Def_DSubmissionAdaptiveNativeLinearChargedMembersRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # One multiscale boundary run: OK with ordinary work plus callback prices -/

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

/-! ## The composite -/

/-- Injection keeps the shape of the free bank (as `GradeBoundaryLinkRAM.add_shape`). -/
theorem addBank_shape (c : ℂ) (u v : Data) (W R V : ℕ) (hu : Rectangular W R V u) :
    Rectangular W R V (MiddleGradeInjectionRAM.addBank c u v) := by
  refine ⟨hu.1, fun l hl => ?_⟩
  change ((Tape.tab u.len _).look l (Tape.empty _)).len = R ∧ _
  rw [Tape.look_tab, if_pos (hu.1 ▸ hl)]
  refine ⟨(hu.2 l hl).1, fun r hr => ?_⟩
  change (((Tape.tab u.len _).look l (Tape.empty _)).look r (Tape.empty _)).len = V
  rw [Tape.look_tab, if_pos (hu.1 ▸ hl)]
  change ((Tape.tab (u.look l (Tape.empty _)).len _).look r (Tape.empty _)).len = V
  rw [Tape.look_tab, if_pos ((hu.2 l hl).1 ▸ hr)]
  exact (hu.2 l hl).2 r hr

theorem sum_split (n : ℕ) (a b : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ range n, (a i + b i + k) = ∑ i ∈ range n, (a i + k) + ∑ i ∈ range n, b i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

theorem sum_split3 (n : ℕ) (a b c : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ range n, (a i + b i + c i + k) =
      ∑ i ∈ range n, (a i + c i + k) + ∑ i ∈ range n, b i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

/-- The facts the value proofs take as hypotheses, in the forms of
`boundary_rows`, `FreeRects.free_rects_value` and FreeSides. -/
structure BoundaryFacts (U : Data) (p : ℕ → ℕ) (cap : ℕ) : Prop where
  charged : Multiscale.BoundaryRAM.chargedOut h (S.boundaryPlan B m f t src dst hL) U =
    let P := S.chargedPrepared m f t src dst hL
    PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U
  freeShape : Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (2 * (m + S.auxDim) * f))
    (Multiscale.BoundaryRAM.freeOut h (S.boundaryPlan B m f t src dst hL) U)
  chargedRun : ChargedPiecesRun hL t src dst h (m := m) (f := f) U
  freeRun : FreePiecesRun B m f t src dst h
    (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
  freeImage : Multiscale.BoundaryRAM.egressAt h (S.boundaryPlan B m f t src dst hL) U 0 =
    let P := S.freePrepared B m f t src dst
    PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2
      (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
  leavesShape : Rectangular (S.level B (srcOK S B) S.d).length ((2 * t).choose src)
    (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t src dst hL) U)
  trees : TreeWidthsAll B m f h
      (fun n e => p (f * (LinearBundleRAM.axes (TreeBundleRAM.flagsAt
        (if n < S.d then S.ingressLevel B m n else S.egressLevel B m (n - S.d)) e)).card)) cap
  frees : ∀ σ ∈ S.keyList B,
    AtWidth h (f * (2 * S.hsOf σ)) (p (f * (2 * S.hsOf σ))) cap ∧
    AtWidth h (f * (2 * S.hdOf σ)) (p (f * (2 * S.hdOf σ))) cap
  chargedWidth : AtWidth h (f * (2 * (S.auxDim + 1))) (p (f * (2 * (S.auxDim + 1)))) cap

/-- One multiscale boundary run: OK with the ordinary work plus the callback price,
a rectangular image, and the value-side facts. -/
theorem boundary_ok (hS : BoundarySetup S m f t src dst) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (2 * (m + S.auxDim) * f)) U)
    (p : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap)
    (hcall : ∀ u ∈ boundaryCallbacks B m f t src dst, AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    (Multiscale.BoundaryRAM.execute.run h (plan, U)).OK (Multiscale.BoundaryRAM.image h plan U)
        (boundaryWork B m f t src dst + price p (boundaryCallbacks B m f t src dst)) cap ∧
      Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (2 * (m + S.auxDim) * f))
        (Multiscale.BoundaryRAM.image h plan U) ∧
      BoundaryFacts B m f t src dst hL h U p cap := by
  intro plan
  have hV := vol_comm S m f
  have hU' : Rectangular (2 ^ S.labelBits) ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) U := hV ▸ hU
  have hcIn : ∀ u ∈ ingressCallbacks B m f t src, AtWidth h u (p u) cap := fun u hu =>
    hcall u (by unfold boundaryCallbacks; simp [hu])
  have hcFr : ∀ u ∈ freeCallbacks B m f t src dst, AtWidth h u (p u) cap := fun u hu =>
    hcall u (by unfold boundaryCallbacks; simp [hu])
  have hcEg : ∀ u ∈ egressCallbacks B m f t dst, AtWidth h u (p u) cap := fun u hu =>
    hcall u (by unfold boundaryCallbacks; simp [hu])
  have hcCh : ∀ u ∈ chargedCallbacks (S := S) m f t src dst, AtWidth h u (p u) cap := fun u hu =>
    hcall u (by unfold boundaryCallbacks; simp [hu])
  have hlenI : plan.1.1.2.len = S.d := Tape.len_tab _ _
  have hlenE : plan.1.2.2.1.len = S.d := Tape.len_tab _ _
  have hroot := (root_ok B m f t src dst hL h hS U hU' cap hcap).1
  obtain ⟨hIrect, hIlev⟩ := ingress_ok B m f t src dst hL h hS U hU' p cap hcap hcIn
  have hleaves : Rectangular (S.level B (srcOK S B) S.d).length ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.leaves h plan U) := by
    have := hIrect S.d le_rfl
    unfold Multiscale.BoundaryRAM.leaves
    rw [hlenI]
    exact this
  obtain ⟨hfree, hfreeRun, hfreeShape⟩ :=
    free_ok B m f t src dst hL h hS _ hleaves p cap hcap hcFr
  have hfreeImage : Multiscale.BoundaryRAM.egressAt h plan U 0 =
      let P := S.freePrepared B m f t src dst
      PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2
        (Multiscale.BoundaryRAM.leaves h plan U) := hfree.result
  have h0 : Rectangular (S.level B (dstOK S B) S.d).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim)))) (Multiscale.BoundaryRAM.egressAt h plan U 0) := by
    rw [hfreeImage]; exact hfreeShape
  obtain ⟨hErect, hEgress, hFold⟩ := egress_ok B m f t src dst hL h hS U p cap hcap h0 hcEg
  have hX : Rectangular (S.level B (dstOK S B) 0).length ((2 * t).choose dst)
      (2 ^ (f * (2 * (m + S.auxDim))))
      (Multiscale.BoundaryRAM.egressAt h plan U plan.1.2.2.1.len) := by
    have := hErect S.d le_rfl
    rw [Nat.sub_self] at this
    rw [hlenE]
    exact this
  obtain ⟨hfinal, hfinalShape⟩ := final_ok B m f t src dst hL h hS U cap hcap hX
  obtain ⟨hch, hchImage, hchRun, -⟩ := charged_ok B m f t src dst hL h hS U hU' p cap hcap hcCh
  have hWRV : 2 ^ S.labelBits + (2 * t).choose dst + 2 ^ (f * (2 * (m + S.auxDim))) ≤ cap := by
    refine le_trans ?_ hcap
    unfold boundaryCap
    dsimp only
    generalize (2:ℕ) ^ S.labelBits = A
    generalize (2:ℕ) ^ (f * (2 * (m + S.auxDim))) = V
    omega
  have hn : plan.1.1.2.len ≤ cap := by
    rw [hlenI]; refine le_trans ?_ hcap; unfold boundaryCap; dsimp only
    generalize (2:ℕ) ^ S.labelBits = A
    generalize (2:ℕ) ^ (f * (2 * (m + S.auxDim))) = V
    omega
  have hm : plan.1.2.2.1.len ≤ cap := by
    rw [hlenE]; refine le_trans ?_ hcap; unfold boundaryCap; dsimp only
    generalize (2:ℕ) ^ S.labelBits = A
    generalize (2:ℕ) ^ (f * (2 * (m + S.auxDim))) = V
    omega
  have hexec := Multiscale.BoundaryRAM.execute_ok h plan U cap (2 ^ S.labelBits) ((2 * t).choose dst)
    (2 ^ (f * (2 * (m + S.auxDim))))
    (fun _ => chirpWork (S := S) m f ((2 * t).choose src))
    (fun i => treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length ((2 * t).choose src) +
      price p (treeCallbacks f ((2 * t).choose src) (S.ingressLevel B m i)))
    (fun _ => freeWork B m f t src dst + price p (freeCallbacks B m f t src dst))
    (fun i => treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length ((2 * t).choose dst) +
      price p (treeCallbacks f ((2 * t).choose dst) (S.egressLevel B m (S.d - 1 - i))))
    (fun i => foldWork B m f t dst i)
    (fun _ => chirpWork (S := S) m f ((2 * t).choose dst))
    (fun _ => chargedWork (S := S) m f t dst + price p (chargedCallbacks (S := S) m f t src dst))
    hn hm hroot hIlev ⟨rfl, hfree.time, hfree.bound, hfree.valid⟩ hEgress hFold hfinal
    ⟨rfl, hch.time, hch.bound, hch.valid⟩ hfinalShape hWRV
  have hshape : Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (2 * (m + S.auxDim) * f))
      (Multiscale.BoundaryRAM.image h plan U) := by
    rw [hV]
    exact addBank_shape 1 _ _ _ _ _ hfinalShape
  refine ⟨hexec.mono ?_ le_rfl, hshape, ?_⟩
  · rw [hlenI, hlenE, sum_split, sum_split3, price_callbacks]
    unfold boundaryWork
    dsimp only
    generalize ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length
      ((2 * t).choose src) + 41) = A1
    generalize ∑ i ∈ range S.d, price p (treeCallbacks f ((2 * t).choose src)
      (S.ingressLevel B m i)) = A2
    generalize ∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length
      ((2 * t).choose dst) + foldWork B m f t dst i + 110) = A3
    generalize ∑ i ∈ range S.d, price p (treeCallbacks f ((2 * t).choose dst)
      (S.egressLevel B m (S.d - 1 - i))) = A4
    generalize 150 * (2 ^ S.labelBits + 1) * ((2 * t).choose dst + 1) *
      (2 ^ (f * (2 * (m + S.auxDim))) + 1) = C
    omega
  · exact
      { charged := hchImage
        freeShape := hV ▸ hfinalShape
        chargedRun := hchRun
        freeRun := hfreeRun
        freeImage := hfreeImage
        leavesShape := hleaves
        trees := tree_widths_all B m f t src dst h hS p cap hcall
        frees := free_call_widths B m f t src dst h hS p cap hcall
        chargedWidth := charged_call_width B m f t src dst h p cap hcall }

end
end Multiscale.Shape


