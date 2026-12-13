-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.u2_two_atom_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:26.312761+00:00
-- url     : https://prove2.me/submissions/111ea893-9eff-4067-8332-b64310ca5158

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution :
    let vp : GInt × GInt := (GInt.one, GInt.imUnit)
    let vm : GInt × GInt := (GInt.one, GInt.neg GInt.imUnit)
    -- Off-diagonal entry of v_+ v_+^* + v_- v_-^* is 0, diagonal entries are 2:
    vp.1 * vp.2.conj + vm.1 * vm.2.conj = GInt.zero ∧
    vp.1 * vp.1.conj + vm.1 * vm.1.conj = ⟨2, 0⟩ ∧
    vp.2 * vp.2.conj + vm.2 * vm.2.conj = ⟨2, 0⟩ := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
