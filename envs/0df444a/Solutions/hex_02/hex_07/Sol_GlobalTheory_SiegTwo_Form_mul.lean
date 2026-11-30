-- Prove2me | solution 1 for GlobalTheory.SiegTwo.Form.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:07:11.223682+00:00
-- url     : https://prove2.me/submissions/4f2c81a9-f07a-4372-88e8-207d1af1b5a0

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
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul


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
namespace Form
theorem _root_.solution (hv : v ≠ 0) {f l f' l' : ℂ → ℂ} (h : Form M A v f l) (h' : Form M A v f' l') :
    Form M A v (fun z => f z * f' z) (fun z => l z + l' z) := by
  obtain ⟨k, i, σ, U, L, h1, h2, h3, h4⟩ := h
  obtain ⟨k', i', σ', U', L', h1', h2', h3', h4'⟩ := h'
  refine ⟨k + k', i + i', σ * σ', _, _, ?_, ?_, h3.mul hv h3', fun z a b => ?_⟩
  · rcases h1 with rfl | rfl <;> rcases h1' with rfl | rfl <;> simp
  · have := dvd_add h2 h2'
    rwa [show k - A * i + (k' - A * i') = k + k' - A * (i + i') by ring] at this
  · simp only [(h4 z a b).1, (h4 z a b).2, (h4' z a b).1, (h4' z a b).2, zpow_add₀ a, zpow_add₀ hv]
    push_cast
    constructor <;> ring
end Form
end GlobalTheory.SiegTwo
