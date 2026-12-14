-- Prove2me | Definitions.hex_97.hex_a4.Def_DSubmissionMultiscaleBoundaryValue2
-- name    : DSubmissionMultiscaleBoundaryValue2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:03:35.892729+00:00
-- url     : https://prove2.me/theorems/97a47814-bc49-5bab-b4ec-4c88e2e3a021
-- title:
--   D module Submission.Multiscale.BoundaryValue
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_bd.hex_5c.Def_DSubmissionMultiscaleChargedValue3
import Definitions.hex_b3.hex_c3.Def_DSubmissionMultiscalePlanBoundary2
import Definitions.hex_f8.hex_a0.Def_DSubmissionMultiscaleFreeBundleZero
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # One grade boundary of the multiscale native computes the ranked row

The executor's image (free part plus charged part with the identity ranks) is,
row by row, `PackedMiddleSemantics.rankedRow` for the physical queries. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t src dst : ℕ) (hL : Odd S.L) (h : Handler ChildPort)

omit B in
/-- Free correction plus charged mask, summed over source labels, leaves the
diagonal label. -/
theorem combine {Λ κ : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype κ]
    (ft ch : Λ → ℂ) (w : Λ) (hid : ∀ v, ch v + ft v = if v = w then 1 else 0)
    (Z : κ → Prop) [DecidablePred Z] (X : κ → Λ → ℂ) :
    ∑ v, ft v * ∑ j, (if Z j then 0 else X j v) + ∑ j, (if Z j then 0 else ∑ v, ch v * X j v) =
      ∑ j, if Z j then 0 else X j w := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : Z j
  · simp [hz]
  · simp only [hz, ite_false, ← Finset.sum_add_distrib, ← add_mul]
    rw [Finset.sum_eq_single w]
    · rw [add_comm, hid w, if_pos rfl, one_mul]
    · intro v _ hv; rw [add_comm, hid v, if_neg hv, zero_mul]
    · simp

theorem boundary_rows (hlab : LabelFacts S) (hf : 0 < f) (hm : 2 * t = m + 1) (hm0 : 0 < m)
    (U : Data)
    (hU : Rectangular (2 ^ S.labelBits) ((2 * t).choose src) (2 ^ (2 * (m + S.auxDim) * f)) U)
    (hfree : ∀ (w : S.Label) (r : ℕ), r < (2 * t).choose dst → ∀ y : Addr S m f,
      cell (Multiscale.BoundaryRAM.freeOut h (S.boundaryPlan B m f t src dst hL) U) (S.labelCode w) r
          ((bits _).loc (original m S.auxDim f y)) =
        ∑ v : S.Label, ((S.freeTarget v w : ℚ) : ℂ) * ∑ j : Fin m,
          if (rankTape t j.val src dst).look r 0 = 0 then 0 else
          ∑ x : Addr S m f, (S.frames hL S.auxIndex).bundle v w j y x *
            cell U (S.labelCode v) ((rankTape t j.val src dst).look r 0 - 1)
              ((bits _).loc (original m S.auxDim f x)))
    (hcharged : Multiscale.BoundaryRAM.chargedOut h (S.boundaryPlan B m f t src dst hL) U =
      let P := S.chargedPrepared m f t src dst hL
      PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U)
    (hfreeShape : Rectangular (2 ^ S.labelBits) ((2 * t).choose dst) (2 ^ (2 * (m + S.auxDim) * f))
      (Multiscale.BoundaryRAM.freeOut h (S.boundaryPlan B m f t src dst hL) U))
    (hcrun : ChargedPiecesRun hL t src dst h (m := m) (f := f) U) (rp cap : ℕ)
    (hcc : RectangleCallbackLedgerRAM.AtWidth h (f * (2 * (S.auxDim + 1))) rp cap)
    (l : ℕ) (hl : l < 2 ^ S.labelBits) (i : ℕ) (hi : i < (2 * t).choose dst) :
    (fun x : Fin (2 ^ (2 * (m + S.auxDim) * f)) =>
      cell (Multiscale.BoundaryRAM.image h (S.boundaryPlan B m f t src dst hL) U) l i x.val) =
      PackedMiddleSemantics.rankedRow (PackedWalshGauge.physicalQuery S.auxDim f hm) src dst U l i := by
  funext x
  obtain ⟨y, rfl⟩ := (PackedWalshGauge.address m S.auxDim f).surjective x
  obtain ⟨w, rfl⟩ : ∃ w : S.Label, S.labelCode w = l := ⟨_, hlab.code_of l hl⟩
  let A := PackedWalshGauge.address m S.auxDim f
  let Φ := S.frames hL S.auxIndex
  have hloc : ∀ z : Addr S m f, (A z).val = (bits _).loc (original m S.auxDim f z) :=
    fun z => (FreeFrameEndpointEntry.original_loc z).symm
  have hx : (A y).val < 2 ^ (2 * (m + S.auxDim) * f) := (A y).isLt
  -- the left side: free plus charged
  have hL1 : cell (Multiscale.BoundaryRAM.image h (S.boundaryPlan B m f t src dst hL) U)
      (S.labelCode w) i (A y).val =
      cell (Multiscale.BoundaryRAM.freeOut h (S.boundaryPlan B m f t src dst hL) U) (S.labelCode w) i (A y).val +
        1 * cell (Multiscale.BoundaryRAM.chargedOut h (S.boundaryPlan B m f t src dst hL) U)
          (S.labelCode w) i (A y).val :=
    MiddleGradeInjectionRAM.addBank_at 1 _ _ _ _ _ hfreeShape _ _ _ hl hi hx
  have hc := charged_value hL t src dst h hlab hf U hcrun rp cap hcc w i hi y
  dsimp only at hc
  show cell (Multiscale.BoundaryRAM.image h (S.boundaryPlan B m f t src dst hL) U)
      (S.labelCode w) i (A y).val = _
  rw [hL1, one_mul, hloc y, hfree w i hi y, hcharged]
  dsimp only
  rw [hc]
  -- the right side: split the queries
  let Q := PackedWalshGauge.physicalQuery S.auxDim f hm
  let J := fun (j : Fin (2 * t)) =>
    let z := (QueryGradeDirectoryRAM.ranks (2 ^ (2 * t)) (2 ^ j.val)
      (SparseMiddleGradesRAM.grade (2 * t) src) (SparseMiddleGradesRAM.grade (2 * t) dst)).look i 0
    if z = 0 then 0 else (Q j •
      (fun p => cell U (S.labelCode w) (z - 1) p.val : PackedMiddleSemantics.Row (2 ^ (2 * (m + S.auxDim) * f)))) (A y)
  have he : PackedMiddleSemantics.rankedRow Q src dst U (S.labelCode w) i (A y) = ∑ j : Fin (2 * t), J j := by
    let lane (j : Fin (2 * t)) : Fin (2 ^ (2 * (m + S.auxDim) * f)) → ℂ :=
      let z := (QueryGradeDirectoryRAM.ranks (2 ^ (2 * t)) (2 ^ j.val)
        (SparseMiddleGradesRAM.grade (2 * t) src) (SparseMiddleGradesRAM.grade (2 * t) dst)).look i 0
      if z = 0 then 0 else Q j •
        (fun p => cell U (S.labelCode w) (z - 1) p.val : PackedMiddleSemantics.Row (2 ^ (2 * (m + S.auxDim) * f)))
    change (∑ j : Fin (2 * t), lane j) (A y) = _
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    unfold J lane
    dsimp only
    split <;> rfl
  have hJ : ∀ j : Fin m, J (finCongr hm.symm j.castSucc) =
      if (rankTape t j.val src dst).look i 0 = 0 then 0 else
        ∑ x : Addr S m f, Φ.bundle w w j y x *
          cell U (S.labelCode w) ((rankTape t j.val src dst).look i 0 - 1)
            ((bits _).loc (original m S.auxDim f x)) := by
    intro j
    unfold J
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc]
    change (if (rankTape t j.val src dst).look i 0 = 0 then 0 else _) = _
    split
    · rfl
    · rw [FrameKernel.Frames.physical_row Φ w hm j]
      exact Finset.sum_congr rfl fun x _ => by rw [hloc x]; rfl
  have hI : J (finCongr hm.symm (Fin.last m)) =
      if (rankTape t m src dst).look i 0 = 0 then 0 else
        cell U (S.labelCode w) ((rankTape t m src dst).look i 0 - 1) ((bits _).loc (original m S.auxDim f y)) := by
    unfold J
    simp only [finCongr_apply, Fin.val_cast, Fin.val_last]
    change (if (rankTape t m src dst).look i 0 = 0 then 0 else _) = _
    split
    · rfl
    · show (PackedWalshGauge.physicalQuery S.auxDim f hm ((Fin.last m).cast hm.symm) •
        (_ : PackedMiddleSemantics.Row (2 ^ (2 * (m + S.auxDim) * f)))) (A y) = _
      rw [PackedWalshGauge.physical_identity, one_smul, hloc y]
      rfl
  rw [he, ← Equiv.sum_comp (finCongr hm.symm), Fin.sum_univ_castSucc,
    Finset.sum_congr rfl (fun j _ => hJ j), hI, add_left_comm, add_comm]
  congr 1
  exact combine (fun v => ((S.freeTarget v w : ℚ) : ℂ)) (fun v => ((S.charged v w : ℚ) : ℂ)) w
    (fun v => by rw [← Rat.cast_add, S.identity v w]; split_ifs <;> simp)
    (fun j : Fin m => (rankTape t j.val src dst).look i 0 = 0)
    (fun j v => ∑ x : Addr S m f, Φ.bundle v w j y x *
      cell U (S.labelCode v) ((rankTape t j.val src dst).look i 0 - 1)
        ((bits _).loc (original m S.auxDim f x)))

end
end Multiscale.Shape


