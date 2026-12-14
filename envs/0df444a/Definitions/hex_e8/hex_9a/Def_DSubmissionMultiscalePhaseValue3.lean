-- Prove2me | Definitions.hex_e8.hex_9a.Def_DSubmissionMultiscalePhaseValue3
-- name    : DSubmissionMultiscalePhaseValue3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:04:34.137984+00:00
-- url     : https://prove2.me/theorems/e89acf7f-7b92-5ee4-87a2-29be0e9cba9a
-- title:
--   D module Submission.Multiscale.PhaseValue
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b3.hex_c3.Def_DSubmissionMultiscalePlanBoundary2
import Definitions.hex_39.hex_0f.Def_DSubmissionMultiscaleComposite2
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
set_option maxHeartbeats 2000000

/-! # The value of a chirp phase

The chirp phase of the plan is a signed diagonal: each cell is multiplied by the
sign of the aux chirp of its address. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open AdaptiveDFT.FreeFrameEndpointEntry (original)
noncomputable section

variable {S : Shape} {m f : ℕ} (h : Handler ChildPort)

theorem signed_val_ph (x : F) : AdaptiveDFT.FreeRectangleEndpointsRAM.signed x.val 1 = sign x := by
  rcases bit_cases x with rfl | rfl
  · rfl
  · have h1 : (1 : F).val = 1 := rfl
    simp [AdaptiveDFT.FreeRectangleEndpointsRAM.signed, sign, h1]

theorem lift_refl {k n : ℕ} (x : Bits (k*n)) : ColumnChart.lift (f := k) (Equiv.refl _) x = x := by
  simp [ColumnChart.lift]

theorem chirp_value (_hf : 0 < f) (hH : 0 < m + S.auxDim) (R : ℕ) (X : Data)
    (hX : Rectangular (2 ^ S.labelBits) R (2 ^ (f * (2 * (m + S.auxDim)))) X) :
    let Y := (Multiscale.BoundaryRAM.phaseBill h (S.chirpPhase m f R) X).val
    Rectangular (2 ^ S.labelBits) R (2 ^ (f * (2 * (m + S.auxDim)))) Y ∧
    ∀ l < 2 ^ S.labelBits, ∀ r < R, ∀ y : Addr S m f,
      cell Y l r ((bits _).loc (original m S.auxDim f y)) =
        sign (auxChirp y) * cell X l r ((bits _).loc (original m S.auxDim f y)) := by
  intro Y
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
  have hok := AdaptiveDFT.FreeRectangleEndpointsRAM.phase_ok true h H m 0 f R W V
    (D.len + R + V + 2 * H + 4) 1 D X hH (by omega) rfl hX hs le_rfl
    (fun e _ r _ k hk => absurd hk (by rw [hcount]; omega))
  have hY : Y = AdaptiveDFT.FreeRectangleEndpointsRAM.image true h H m 0 f R 1 D X := hok.result
  refine ⟨?_, ?_⟩
  · rw [hY]
    have hsh := AdaptiveDFT.FreeRectangleEndpointsRAM.image_shape true h H m 0 f R W V 1 D X hX hs
    rw [hDlen] at hsh
    exact hsh
  · intro l hl r hr y
    have hlD : l < D.len := hDlen ▸ hl
    let x := original m S.auxDim f y
    let v := AdaptiveDFT.FreeRectangleEndpointsRAM.dataRow true D X l r
    have hrow : cell Y l r ((bits _).loc x) =
        (AdaptiveDFT.FreeRectangleEndpointsRAM.rowImage true h H m 0 f 1 C.tape v).look
          ((bits _).loc x) 0 := by
      rw [hY]
      simp only [cell, AdaptiveDFT.FreeRectangleEndpointsRAM.image, Tape.look_tab, if_pos hlD,
        if_pos hr, hmap l hlD, v]
    have hbund : AdaptiveDFT.FreeRectangleEndpointsRAM.bundled h H m 0 f v = v := by
      have hc : (AdaptiveDFT.LinearBundleRAM.axes (AdaptiveDFT.FreeRectangleEndpointsRAM.flags H m 0)).card = 0 :=
        AdaptiveDFT.LinearBundleAxesRAM.auxiliary_axes hH (by omega)
      unfold AdaptiveDFT.FreeRectangleEndpointsRAM.bundled
      rw [hc, Nat.mul_zero, if_pos rfl]
    have hcode : AdaptiveDFT.ChargedBundleSemantics.code C x =
        ((bits _).loc x, (ColumnChart.signOf (f := f) (S.auxChirpCol m ∘ Transport.colSplit) x).val) := by
      rw [show C = ColumnChart.chart (f := f) (Equiv.refl _) (S.auxChirpCol m ∘ Transport.colSplit) from rfl,
        ColumnChart.code_chart, lift_refl]
    have hsign : ColumnChart.signOf (f := f) (S.auxChirpCol m ∘ Transport.colSplit) x = auxChirp y :=
      Transport.signOf_original (S.auxChirpCol m) y
    rw [hrow]
    change (AdaptiveDFT.FreeRectangleEndpointsRAM.reindexed true C.tape
      (AdaptiveDFT.FreeRectangleEndpointsRAM.bundled h H m 0 f v) 1).look ((bits _).loc x) 0 = _
    rw [hbund, AdaptiveDFT.FreeRectangleEndpointsRAM.readout_at _ _ _ _
      ((bits _).bd x |>.trans_eq C.length.symm)]
    change 1 * AdaptiveDFT.FreeRectangleEndpointsRAM.signed (AdaptiveDFT.ChargedBundleSemantics.code C x).2
      (v.look (AdaptiveDFT.ChargedBundleSemantics.code C x).1 0) = _
    rw [hcode, hsign, AdaptiveDFT.ChargedBundleSemantics.signed_eq, signed_val_ph, one_mul]
    rfl

end
end Multiscale.Shape


