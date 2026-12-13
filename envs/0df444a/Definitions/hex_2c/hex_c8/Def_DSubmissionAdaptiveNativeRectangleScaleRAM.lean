-- Prove2me | Definitions.hex_2c.hex_c8.Def_DSubmissionAdaptiveNativeRectangleScaleRAM
-- name    : DSubmissionAdaptiveNativeRectangleScaleRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:24:50.280519+00:00
-- url     : https://prove2.me/theorems/2cc82c29-ac14-56c4-ba21-00af89be1479
-- title:
--   D module Submission.AdaptiveNative.RectangleScaleRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_49.hex_e6.Def_DSubmissionAdaptiveNativeMiddleGaugeReadoutRAM
import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Common scalar normalization of the physical rectangles -/

namespace AdaptiveDFT.RectangleScaleRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
noncomputable section

/-- Divide the unnormalized paired kernel by the size of one active half. -/
def compile : Prog false (p w w) sc :=
  .comp (.atom (.int .mul)) (.comp MiddleGaugeReadoutRAM.twoPower (.atom .inv))

theorem compile_ok (d f : ℕ) :
    (run compile (d,f)).OK (((2:ℂ)^(d*f))⁻¹) (15*(d*f+1)+4) (d*f) := by
  let n := d*f
  have hmul : (run (.atom (.int .mul) : Prog false (p w w) w) (d,f)).OK n 1 n := Bill.word_ok le_rfl
  have hp := MiddleGaugeReadoutRAM.twoPower_ok n n le_rfl
  have hpow : (2:ℂ)^n≠0 := pow_ne_zero _ (by norm_num)
  have hi : (run (.atom .inv : Prog false sc sc) ((2:ℂ)^n)).OK (((2:ℂ)^n)⁻¹) 1 n :=
    ⟨rfl,le_rfl,Nat.zero_le _,hpow⟩
  have h := LinearAuxiliaryMatrixRAM.seq hmul (LinearAuxiliaryMatrixRAM.seq hp hi)
  exact h.mono (by unfold n; omega) le_rfl

end
end AdaptiveDFT.RectangleScaleRAM


