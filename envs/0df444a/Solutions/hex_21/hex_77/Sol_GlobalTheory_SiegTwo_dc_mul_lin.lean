-- Prove2me | solution 1 for GlobalTheory.SiegTwo.dc_mul_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:09.386797+00:00
-- url     : https://prove2.me/submissions/7a284a30-eacf-49fb-8e0f-0977047ff694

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
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_SiegTwo_dc_mul
import Theorems.hex_c4.hex_93.Thm_GlobalTheory_SiegTwo_hol_frac
import Theorems.hex_23.hex_dc.Thm_GlobalTheory_SiegTwo_dc_lin
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_QFam_HasQ_const_mul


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
theorem _root_.solution {U L : ℂ → ℂ} (h1 : Hol U) (h2 : Hol L) {w : ℂ} (hw : ‖w‖ ≤ 1) (J : ℂ) {e n : ℕ} (h : n < e) :
    dc (fun z => U z * (1 - w * z ^ e)) (fun z => L z + -J * (w * z ^ e / (1 - w * z ^ e))) n = dc U L n := by
  have he : 0 < e := by omega
  rw [dc_mul h1 h2 (by unfold Hol; fun_prop) ((hol_frac hw he).const_mul _), Finset.sum_eq_single (n, 0)]
  · rw [dc_lin hw J he]; simp [he.ne, dm]
  · intro p hp hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 : p.2 ≠ 0 := fun h2 => hne (Prod.ext (by simp; omega) h2)
    rw [dc_lin hw J he]; simp [h2, show p.2 ≠ e by omega, dm]
  · simp
end GlobalTheory.SiegTwo
