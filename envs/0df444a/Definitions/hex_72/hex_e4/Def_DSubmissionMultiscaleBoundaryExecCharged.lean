-- Prove2me | Definitions.hex_72.hex_e4.Def_DSubmissionMultiscaleBoundaryExecCharged
-- name    : DSubmissionMultiscaleBoundaryExecCharged
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:03:38.303412+00:00
-- url     : https://prove2.me/theorems/72e4d355-fdf3-5077-b9e2-40b448db37c8
-- title:
--   D module Submission.Multiscale.BoundaryExecCharged
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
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

/-! # Boundary execution: charged rectangles -/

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

omit B in
theorem sum_map_getD {α : Type*} (l : List α) (d : α) (g : α → ℕ) :
    (l.map g).sum = ∑ i ∈ range l.length, g (l.getD i d) := by
  have H : l.map g = List.ofFn (fun i : Fin l.length => g l[i]) := by
    apply List.ext_getElem <;> simp
  rw [H, List.sum_ofFn, Finset.sum_range]
  apply sum_congr rfl
  intro i _
  rw [List.getD_eq_getElem l d i.isLt]
  rfl

omit B in
theorem rankTape_len (j : ℕ) : (rankTape t j src dst).len = (2 * t).choose dst := by
  simp [rankTape, QueryGradeDirectoryRAM.ranks, Tape.len_tab, SparseMiddleGradesRAM.grade_len]

omit B in
theorem activeFlags_len (j : Fin m) :
    (activeFlags (S := S) j).len = 2 * (m + S.auxDim) := by
  simp [activeFlags]

omit B in
theorem look_prepared (k : ℕ) (hk : k < (S.chargedGroups).length) :
    (S.chargedPrepared m f t src dst hL).2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank =
      (0, S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0)),
        FreeRectangleBoundaryRAM.Plan.blank) := by
  simp only [chargedPrepared, Tape.look_tab, if_pos hk]

omit B in
theorem queries_len (g : Finset (Fin S.L) × S.Label) :
    (S.chargedPlan m f t src dst hL g).2.len = m := by
  simp [chargedPlan, ChargedRectangleBoundaryRAM.plan]

omit B in
theorem localWork_eq (g : Finset (Fin S.L) × S.Label) :
    ChargedRectangleBoundaryRAM.localWork (S.members g).length ((2 * t).choose dst)
        (2 ^ (f * (2 * (m + S.auxDim)))) (S.chargedPlan m f t src dst hL g).2 + 18 =
      chargedGroupWork (S := S) m f t dst (S.members g).length := by
  unfold ChargedRectangleBoundaryRAM.localWork chargedGroupWork
  rw [queries_len]
  have hj : ∀ j ∈ range m, ChargedRectangleQueriesRAM.localWork (2 ^ (f * (2 * (m + S.auxDim))))
      (ChargedRectangleQueriesRAM.atQuery (S.chargedPlan m f t src dst hL g).2 j) =
      440 * ((2 * t).choose dst + 1) * (2 ^ (f * (2 * (m + S.auxDim))) + 1) * ((S.members g).length + 1) +
        1500 * ((2 * t).choose dst + 1) * (2 ^ (f * (2 * (m + S.auxDim))) + 1) + 40 := by
    intro j hj
    rw [atQuery_plan (f := f) hL t src dst g ⟨j, mem_range.mp hj⟩]
    simp only [ChargedRectangleQueriesRAM.localWork, cq, rankTape_len, Tape.len_tab]
  rw [sum_congr rfl hj, sum_const, card_range, smul_eq_mul]

omit B in
theorem piece_ok (hS : BoundarySetup S m f t src dst) (U : Data) (p : ℕ → ℕ) (cap : ℕ)
    (k : ℕ) (hk : k < (S.chargedGroups).length)
    (hcapM : 2 ^ (f * (2 * (m + S.auxDim))) + (2 * t).choose src + (2 * t).choose dst +
        (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length + m + 2 * (m + S.auxDim) + 8 ≤ cap)
    (hchild : ∀ u ∈ PreparedRectangleInvoice.Charged.widths f
        (S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))),
        AtWidth h u (p u) cap) :
    (PreparedGradeBoundaryRAM.piece h (S.chargedPrepared m f t src dst hL).2.2.2 U k).OK
      (ChargedRectangleBoundaryRAM.image h f
        (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length ((2 * t).choose dst)
        (2 ^ (f * (2 * (m + S.auxDim))))
        (((ChargedMask.coeff S.r S.p₀ ((S.chargedGroups).getD k (∅, fun _ => 0)).1 : ℚ) : ℂ) /
          (2 : ℂ) ^ ((S.auxDim + 1) * f))
        (S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))).1.2.2
        (S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))).2 U)
      (chargedGroupWork (S := S) m f t dst
          (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length +
        price p (PreparedRectangleInvoice.Charged.widths f
          (S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))))) cap := by
  set g := (S.chargedGroups).getD k (∅, fun _ => 0) with hg
  unfold PreparedGradeBoundaryRAM.piece
  rw [look_prepared m f t src dst hL k hk]
  have hQ := queries_len m f t src dst hL g
  have hfits : ∀ j < (S.chargedPlan m f t src dst hL g).2.len,
      ChargedRectangleQueriesRAM.IndexFits f (2 ^ (f * (2 * (m + S.auxDim)))) ((2 * t).choose src) cap
        (ChargedRectangleQueriesRAM.atQuery (S.chargedPlan m f t src dst hL g).2 j) := by
    intro j hj
    rw [hQ] at hj
    rw [atQuery_plan (f := f) hL t src dst g ⟨j, hj⟩]
    have hm := hS.m_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 0 < (activeFlags (S := S) ⟨j, hj⟩).len
      rw [activeFlags_len]; omega
    · show (activeFlags (S := S) ⟨j, hj⟩).len ≤ cap
      rw [activeFlags_len]; generalize 2 ^ (f * (2 * (m + S.auxDim))) = V at hcapM; omega
    · show f * (2 * (m + S.auxDim)) = f * (activeFlags (S := S) ⟨j, hj⟩).len
      rw [activeFlags_len]
    · show 2 ^ (f * (2 * (m + S.auxDim))) = 2 ^ (f * (activeFlags (S := S) ⟨j, hj⟩).len)
      rw [activeFlags_len]
    · show 2 ^ (f * (2 * (m + S.auxDim))) + (2 * t).choose src + (rankTape t j src dst).len +
        (Tape.tab (S.members g).length _).len + 8 ≤ cap
      rw [rankTape_len, Tape.len_tab]; generalize 2 ^ (f * (2 * (m + S.auxDim))) = V at hcapM ⊢; omega
    · intro i _
      exact rankTape_le t src dst j i
  have hbill := PreparedRectangleInvoice.Charged.bill h f (S.members g).length ((2 * t).choose dst)
    (2 ^ (f * (2 * (m + S.auxDim)))) ((2 * t).choose src) cap
    (((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) / (2 : ℂ) ^ ((S.auxDim + 1) * f))
    (S.chargedPlan m f t src dst hL g).1.2.2 (S.chargedPlan m f t src dst hL g).2 U p
    (by rw [hQ]; generalize 2 ^ (f * (2 * (m + S.auxDim))) = V at hcapM ⊢; omega) hfits hchild
  have hb := PreparedGradeBoundaryRAM.charged_branch_ok h (S.chargedPlan m f t src dst hL g)
    FreeRectangleBoundaryRAM.Plan.blank U _ _ cap hbill
  refine hb.mono ?_ le_rfl
  rw [← localWork_eq m f t src dst hL g]
  exact (Nat.add_right_comm _ _ _).le



theorem charged_ok (hS : BoundarySetup S m f t src dst) (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (f * (2 * (m + S.auxDim)))) U)
    (p : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap)
    (hcall : ∀ u ∈ chargedCallbacks (S := S) m f t src dst, AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    let P := S.chargedPrepared m f t src dst hL
    (Multiscale.BoundaryRAM.preparedBill h plan.2 U).OK (Multiscale.BoundaryRAM.chargedOut h plan U)
        (chargedWork (S := S) m f t dst + price p (chargedCallbacks (S := S) m f t src dst)) cap ∧
      Multiscale.BoundaryRAM.chargedOut h plan U =
        PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U ∧
      ChargedPiecesRun hL t src dst h (m := m) (f := f) U ∧
      Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (f * (2 * (m + S.auxDim))))
        (Multiscale.BoundaryRAM.chargedOut h plan U) := by
  intro plan P
  have hW1 : 1 ≤ 2 ^ S.labelBits := Nat.one_le_two_pow
  have hV1 : 1 ≤ 2 ^ (f * (2 * (m + S.auxDim))) := Nat.one_le_two_pow
  have hPlen : P.2.2.2.len = (S.chargedGroups).length := Tape.len_tab _ _
  have hMs : ∀ k < (S.chargedGroups).length,
      (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length ≤
      ((S.chargedGroups).map fun g => (S.members g).length).sum := by
    intro k hk
    rw [sum_map_getD (S.chargedGroups) (∅, fun _ => 0)]
    exact single_le_sum (f := fun i => (S.members ((S.chargedGroups).getD i (∅, fun _ => 0))).length)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  have hcb : 2 ^ S.labelBits + (2 * t).choose src + (2 * t).choose dst +
      2 ^ (f * (2 * (m + S.auxDim))) + 2 * (m + S.auxDim) + m + (S.chargedGroups).length +
      incidenceCount (S.chargedDirectory) + ((S.chargedGroups).map fun g => (S.members g).length).sum + 16 ≤ cap := by
    refine le_trans ?_ hcap
    dsimp only [boundaryCap]
    generalize 2 ^ (f * (2 * (m + S.auxDim))) = V
    omega
  have hchild : ∀ k < (S.chargedGroups).length, ∀ u ∈ PreparedRectangleInvoice.Charged.widths f
      (S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0))),
      AtWidth h u (p u) cap := by
    intro k hk u hu
    apply hcall
    rw [← chargedCallbacks_eq m f t src dst hL hS]
    unfold PreparedRectangleInvoice.boundaryWidths
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (hPlen ▸ hk), ?_⟩
    rw [look_prepared m f t src dst hL k hk]
    simpa [PreparedRectangleInvoice.pieceWidths] using hu
  have hpiece := fun k (hk : k < (S.chargedGroups).length) =>
    piece_ok m f t src dst hL h hS U p cap k hk
    (by have := hMs k hk; omega) (hchild k hk)
  have hrun := PreparedGradeBoundaryRAM.execute_bound_ok h ((2 * t).choose dst)
    (2 ^ (f * (2 * (m + S.auxDim)))) ((2 * t).choose src) cap (rankTape t m src dst)
    (S.chargedDirectory) P.2.2.2 U
    (fun k => chargedGroupWork (S := S) m f t dst
      (S.members ((S.chargedGroups).getD k (∅, fun _ => 0))).length)
    (fun k => price p (PreparedRectangleInvoice.pieceWidths f
      (P.2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank)))
    (by rw [hPlen]; omega)
    (fun i _ => rankTape_le t src dst m i)
    (by rw [rankTape_len, hU.1]; omega)
    (by have : (S.chargedDirectory).len = 2 ^ S.labelBits := Tape.len_tab _ _
        rw [this]; omega)
    (by
      intro k hk
      rw [hPlen] at hk
      have hp := hpiece k hk
      have e : price p (PreparedRectangleInvoice.pieceWidths f
          (P.2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank)) =
          price p (PreparedRectangleInvoice.Charged.widths f
            (S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0)))) := by
        rw [look_prepared m f t src dst hL k hk]
        simp [PreparedRectangleInvoice.pieceWidths]
      rw [e, hp.result]
      exact hp)
  have hrun' : (Multiscale.BoundaryRAM.preparedBill h plan.2 U).OK
      (PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U)
      (chargedWork (S := S) m f t dst + price p (chargedCallbacks (S := S) m f t src dst)) cap := by
    refine hrun.mono (le_of_eq ?_) le_rfl
    rw [← chargedCallbacks_eq m f t src dst hL hS, PreparedRectangleInvoice.boundary_price, hPlen,
      ← sum_map_getD (S.chargedGroups) (∅, fun _ => 0)
        (fun g => chargedGroupWork (S := S) m f t dst (S.members g).length), rankTape_len, hU.1]
    have : (S.chargedDirectory).len = 2 ^ S.labelBits := Tape.len_tab _ _
    rw [this]
    unfold chargedWork
    rfl
  have hval : Multiscale.BoundaryRAM.chargedOut h plan U =
      PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U := hrun'.result
  refine ⟨⟨rfl, hrun'.time, hrun'.bound, hrun'.valid⟩, hval, ?_, ?_⟩
  · intro k hk
    exact (hpiece k hk).result
  · rw [hval]
    exact PreparedGradeBoundaryRAM.image_rectangular h _ _ _ _ _ U

end
end Multiscale.Shape


