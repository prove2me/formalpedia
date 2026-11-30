-- Prove2me | solution 1 for GlobalTheory.SiegTwo.dc_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:47:45.420408+00:00
-- url     : https://prove2.me/submissions/c71d6ef8-c505-46f2-b089-ac230d8cc2c8

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_81.hex_c3.Thm_GlobalTheory_SiegTwo_tc_add
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_SiegQ_lin_ne_zero
import Theorems.hex_51.hex_57.Thm_GlobalTheory_SiegQ_tc_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution {w : ℂ} (hw : ‖w‖ ≤ 1) (J : ℂ) {e : ℕ} (he : 0 < e) (n : ℕ) :
    dc (fun z => 1 - w * z ^ e) (fun z => -J * (w * z ^ e / (1 - w * z ^ e))) n =
      (if n = 0 then (1, 0) else 0) - if n = e then (w, J * w) else 0 := by
  have : tc (fun z => (1 - w * z ^ e) * (-J * (w * z ^ e / (1 - w * z ^ e)))) =
      tc (fun z => (1 - (J * w) * z ^ e) + -1) :=
    tc_congr fun z hz => by
      have := lin_ne_zero hw he hz
      field_simp
      ring
  simp only [dc, this]
  rw [tc_add (by unfold Hol; fun_prop) (by unfold Hol; fun_prop), tc_lin, tc_lin, tc_const]
  by_cases h0 : n = 0 <;> by_cases h1 : n = e <;> simp [h0, h1, he.ne, he.ne']
end GlobalTheory.SiegTwo
