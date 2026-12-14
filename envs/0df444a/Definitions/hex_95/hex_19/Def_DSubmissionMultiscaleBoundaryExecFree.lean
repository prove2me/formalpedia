-- Prove2me | Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
-- name    : DSubmissionMultiscaleBoundaryExecFree
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:02:08.697666+00:00
-- url     : https://prove2.me/theorems/9519edb0-707a-52f2-9eaa-06e8e5794e3e
-- title:
--   D module Submission.Multiscale.BoundaryExecFree
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_9f.hex_6b.Def_DSubmissionMultiscalePlanTreeFacts2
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

/-! # Boundary execution: free rectangles -/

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

/-- The leader's invoice of one free plan is the per-key block of `freeCallbacks`. -/
theorem free_widths (σ : S.Key) :
    PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst σ) =
      List.replicate (2 ^ S.ell σ * (2 * t).choose src *
        FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hsOf σ) f) (f * (2 * S.hsOf σ)) ++
      List.replicate (2 ^ S.ell σ * (2 * t).choose dst *
        FreeRectangleEndpointsRAM.count (m + S.auxDim) m (S.hdOf σ) f) (f * (2 * S.hdOf σ)) := rfl

theorem price_flatMap {α : Type*} (p : ℕ → ℕ) (L : List α) (g : α → List ℕ) :
    price p (L.flatMap g) = (L.map fun a => price p (g a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [price]

theorem price_freeCallbacks (p : ℕ → ℕ) :
    price p (freeCallbacks B m f t src dst) =
      ((S.keyList B).map fun σ =>
        price p (PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst σ))).sum := by
  unfold freeCallbacks
  rw [price_flatMap]
  rfl

theorem leafIndex_lt (σ : S.Key) (hσ : σ ∈ S.keyList B) (v : S.Label) :
    S.leafIndex B σ v < (S.level B (srcOK S B) S.d).length := by
  unfold leafIndex
  dsimp only
  split_ifs with hm
  · exact List.idxOf_lt_length_of_mem hm
  · obtain ⟨v₀, -, hs, -, -⟩ := keyList_spec B σ hσ
    exact List.length_pos_of_mem (src_leaf B (S.mem_labels_of_code) σ hσ v₀ hs)

theorem chart_entry (C : S.PChart m f) (x : ℕ) (hx : x < 2 ^ (f * (2 * (m + S.auxDim)))) :
    (C.tape.look x (0, 0)).1 < 2 ^ (f * (2 * (m + S.auxDim))) := by
  have := (C.bounded x (by rw [C.length]; exact hx)).1
  rwa [C.length] at this

theorem key_cap (σ : S.Key) (hσ : σ ∈ S.keyList B) (cap : ℕ)
    (hcap : boundaryCap B m f t src dst ≤ cap) :
    2 ^ S.ell σ + 3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ +
      (2 * t).choose src + (2 * t).choose dst +
      2 ^ (f * (2 * (m + S.auxDim))) + 2 * (m + S.auxDim) + m + 16 ≤ cap := by
  have hle : 2 ^ S.ell σ + 3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ ≤
      ((S.keyList B).map fun σ =>
        2 ^ S.ell σ + 3 * (2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))) + S.ell σ).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hσ)
  unfold boundaryCap at hcap
  dsimp only at hcap
  have := Nat.two_pow_pos S.labelBits
  have := Nat.two_pow_pos (f * (2 * (m + S.auxDim)))
  omega

theorem level_cap (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap) :
    (S.keyList B).length + (S.level B (srcOK S B) S.d).length + (S.level B (dstOK S B) S.d).length +
      incidenceCount (S.freeDirectory B) + (2 * t).choose dst +
      2 ^ (f * (2 * (m + S.auxDim))) + 4 ≤ cap := by
  have hle : (S.level B (srcOK S B) S.d).length + (S.level B (dstOK S B) S.d).length ≤
      ∑ i ∈ range (S.d + 1),
        ((S.level B (srcOK S B) i).length + (S.level B (dstOK S B) i).length) :=
    Finset.single_le_sum (f := fun i => (S.level B (srcOK S B) i).length +
      (S.level B (dstOK S B) i).length) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _)
  unfold boundaryCap at hcap
  dsimp only at hcap
  have := Nat.two_pow_pos S.labelBits
  have := Nat.two_pow_pos (f * (2 * (m + S.auxDim)))
  omega

/-! ## One free rectangle -/

theorem free_piece_ok (hS : BoundarySetup S m f t src dst) (X : Data)
    (hX : Rectangular (S.level B (srcOK S B) S.d).length ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) X)
    (p : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap)
    (hcall : ∀ u ∈ freeCallbacks B m f t src dst, AtWidth h u (p u) cap)
    (σ : S.Key) (hσ : σ ∈ S.keyList B) :
    (FreeRectangleBoundaryRAM.execute.run h (S.freePlan B m f t src dst σ, X)).OK
      (FreeRectangleBoundaryRAM.image h (m + S.auxDim) m (S.hsOf σ) (S.hdOf σ) f
        ((2 * t).choose src) ((2 * t).choose dst) (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim))))
        ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t src dst σ).1.2
        (S.freePlan B m f t src dst σ).2.2.2 (S.freePlan B m f t src dst σ).2.1.2.1
        (S.freePlan B m f t src dst σ).2.1.2.2 X)
      (FreeRectangleBoundaryRAM.ordinary (m + S.auxDim) (2 ^ (f * (2 * (m + S.auxDim)))) (S.ell σ)
          (2 ^ S.ell σ) (2 ^ S.ell σ) ((2 * t).choose src) ((2 * t).choose dst) m (2 ^ S.ell σ) +
        price p (PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst σ))) cap := by
  have hkc := key_cap B m f t src dst σ hσ cap hcap
  have hH : 0 < m + S.auxDim := by have := hS.m_pos; omega
  have hsB : m + S.hsOf σ ≤ m + S.auxDim := by have := hsOf_le B hσ; omega
  have hdB : m + S.hdOf σ ≤ m + S.auxDim := by have := hdOf_le σ; omega
  have hChild : ∀ u ∈ PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst σ),
      AtWidth h u (p u) cap := fun u hu =>
    hcall u (List.mem_flatMap.mpr ⟨σ, hσ, by rwa [free_widths] at hu⟩)
  refine PreparedRectangleInvoice.Free.bill h (m + S.auxDim) m (S.hsOf σ) (S.hdOf σ) f
    ((2 * t).choose src) ((2 * t).choose dst) (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim))))
    (S.level B (srcOK S B) S.d).length cap _ _ _ _ _ X p hH hsB hdB rfl hX ?_ ?_ ?_ ?_ ?_ ?_ hChild
  · intro e he
    simp only [Tape.len_tab] at he
    simp only [FreeRectangleEndpointsRAM.indexAt, FreeRectangleEndpointsRAM.mapAt, Tape.look_tab,
      he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨leafIndex_lt B σ hσ _, (S.chartOf m f _).length⟩
  · intro e he
    simp only [Tape.len_tab] at he
    simp only [FreeRectangleEndpointsRAM.indexAt, FreeRectangleEndpointsRAM.mapAt, Tape.look_tab,
      he, ↓reduceIte, Tape.len_tab]
    exact ⟨trivial, (S.chartOf m f _).length⟩
  · simp only [Tape.len_tab]; omega
  · simp only [Tape.len_tab]; omega
  · intro j hj
    simp only [FreePreparedPlanRAM.queries, Tape.len_tab] at hj
    simp only [FreeQueryMixingRAM.queryAt, FreePreparedPlanRAM.queries, Tape.look_tab, hj,
      ↓reduceIte, Tape.len_tab]
    refine ⟨fun l hl x hx => ?_, fun l hl x hx => ?_, fun r _ => rankTape_le t src dst j r⟩
    · simp only [FreeQueryMixingRAM.chartAt, Tape.look_tab, hl, ↓reduceIte, ↓reduceDIte]
      exact chart_entry m f _ x hx
    · simp only [FreeQueryMixingRAM.chartAt, Tape.look_tab, hl, ↓reduceIte, ↓reduceDIte]
      exact chart_entry m f _ x hx
  · unfold FreeQueryMixingRAM.Enough
    simp only [Tape.len_tab, FreePreparedPlanRAM.queries]
    rw [Nat.mul_comm (2 ^ (f * (2 * (m + S.auxDim)))) (2 ^ S.ell σ)]
    omega

/-! ## The free prepared plan -/

theorem free_ok (hS : BoundarySetup S m f t src dst) (X : Data)
    (hX : Rectangular (S.level B (srcOK S B) S.d).length ((2 * t).choose src)
      (2 ^ (f * (2 * (m + S.auxDim)))) X)
    (p : ℕ → ℕ) (cap : ℕ) (hcap : boundaryCap B m f t src dst ≤ cap)
    (hcall : ∀ u ∈ freeCallbacks B m f t src dst, AtWidth h u (p u) cap) :
    let plan := S.boundaryPlan B m f t src dst hL
    let P := S.freePrepared B m f t src dst
    (Multiscale.BoundaryRAM.preparedBill h plan.1.2.1 X).OK
        (PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 X)
        (freeWork B m f t src dst + price p (freeCallbacks B m f t src dst)) cap ∧
      FreePiecesRun B m f t src dst h X ∧
      Rectangular (S.level B (dstOK S B) S.d).length ((2 * t).choose dst)
        (2 ^ (f * (2 * (m + S.auxDim)))) (PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 X) := by
  intro plan P
  let dk : S.Key := ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩
  let σk (k : ℕ) := (S.keyList B).getD k dk
  have hmem : ∀ k < (S.keyList B).length, σk k ∈ S.keyList B := fun k hk => by
    simp only [σk]
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hpiece : ∀ k < (S.keyList B).length,
      (PreparedGradeBoundaryRAM.piece h P.2.2.2 X k).OK
        (FreeRectangleBoundaryRAM.image h (m + S.auxDim) m (S.hsOf (σk k)) (S.hdOf (σk k)) f
          ((2 * t).choose src) ((2 * t).choose dst) (S.ell (σk k)) (2 ^ (f * (2 * (m + S.auxDim))))
          ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t src dst (σk k)).1.2
          (S.freePlan B m f t src dst (σk k)).2.2.2 (S.freePlan B m f t src dst (σk k)).2.1.2.1
          (S.freePlan B m f t src dst (σk k)).2.1.2.2 X)
        (FreeRectangleBoundaryRAM.ordinary (m + S.auxDim) (2 ^ (f * (2 * (m + S.auxDim))))
            (S.ell (σk k)) (2 ^ S.ell (σk k)) (2 ^ S.ell (σk k)) ((2 * t).choose src)
            ((2 * t).choose dst) m (2 ^ S.ell (σk k)) +
          price p (PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst (σk k))) + 18)
        cap := by
    intro k hk
    have hlook : P.2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank =
        (1, ChargedRectangleBoundaryRAM.Plan.blank, S.freePlan B m f t src dst (σk k)) := by
      simp only [P, freePrepared, Tape.look_tab, hk, ↓reduceIte, σk, dk]
    unfold PreparedGradeBoundaryRAM.piece
    rw [hlook]
    exact PreparedGradeBoundaryRAM.free_branch_ok h 1 one_ne_zero _ _ X _ _ cap
      (free_piece_ok B m f t src dst h hS X hX p cap hcap hcall (σk k) (hmem k hk))
  have hlc := level_cap B m f t src dst cap hcap
  have hVpos := Nat.two_pow_pos (f * (2 * (m + S.auxDim)))
  have hrun := PreparedGradeBoundaryRAM.execute_bound_ok h ((2 * t).choose dst)
    (2 ^ (f * (2 * (m + S.auxDim)))) 0 cap (Tape.tab 0 fun _ => 0) (S.freeDirectory B) P.2.2.2 X
    (fun k => FreeRectangleBoundaryRAM.ordinary (m + S.auxDim) (2 ^ (f * (2 * (m + S.auxDim))))
            (S.ell (σk k)) (2 ^ S.ell (σk k)) (2 ^ S.ell (σk k)) ((2 * t).choose src)
            ((2 * t).choose dst) m (2 ^ S.ell (σk k)) + 18)
    (fun k => price p (PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst (σk k))))
    (by simp only [P, freePrepared, Tape.len_tab]; omega)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by simp only [Tape.len_tab, hX.1]; omega)
    (by
      have : (S.freeDirectory B).len = (S.level B (dstOK S B) S.d).length := rfl
      rw [this]; omega)
    (fun k hk => by
      have hk' : k < (S.keyList B).length := hk
      have hb := hpiece k hk'
      exact ⟨rfl, hb.time.trans (by omega), hb.bound, hb.valid⟩)
  refine ⟨?_, fun k hk => (hpiece k hk).result, PreparedGradeBoundaryRAM.image_rectangular h _ _ _ _ _ X⟩
  refine hrun.mono ?_ le_rfl
  have hlen : P.2.2.2.len = (S.keyList B).length := rfl
  have hD : (S.freeDirectory B).len = (S.level B (dstOK S B) S.d).length := rfl
  have hord := sum_range_getD__gc38a73 (S.keyList B) dk (fun σ =>
    FreeRectangleBoundaryRAM.ordinary (m + S.auxDim) (2 ^ (f * (2 * (m + S.auxDim))))
      (S.ell σ) (2 ^ S.ell σ) (2 ^ S.ell σ) ((2 * t).choose src) ((2 * t).choose dst) m
      (2 ^ S.ell σ) + 18)
  have hch := sum_range_getD__gc38a73 (S.keyList B) dk (fun σ =>
    price p (PreparedRectangleInvoice.Free.widths (S.freePlan B m f t src dst σ)))
  rw [hlen, hD, hX.1, Tape.len_tab]
  simp only [σk] at *
  rw [hord, hch, price_freeCallbacks]
  unfold freeWork
  dsimp only
  omega

end
end Multiscale.Shape


