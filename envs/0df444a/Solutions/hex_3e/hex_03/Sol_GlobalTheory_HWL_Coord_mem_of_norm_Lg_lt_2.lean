-- Prove2me | solution 2 for GlobalTheory.HWL.Coord.mem_of_norm_Lg_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T06:37:04.514911+00:00
-- url     : https://prove2.me/submissions/297d8133-1ac7-44a4-b105-17b8bbddfdb4

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Theorems.hex_dd.hex_63.Thm_GlobalTheory_HWL_Coord_norm_coe_unit
import Theorems.hex_7b.hex_7c.Thm_GlobalTheory_HWL_Coord_Lg_mul
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_HWL_Coord_Lg_inv
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_HWL_Coord_Lg_pow
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_HWL_Coord_norm_Lg
import Theorems.hex_c7.hex_3c.Thm_GlobalTheory_HWL_Coord_norm_le_iff_dvd
import Theorems.hex_54.hex_e3.Thm_GlobalTheory_PadicLogUnits_logZl_hom
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
variable {S : Subgroup ℤ_[l]ˣ} {s d : ℕ}
namespace GlobalTheory.HWL.Coord
theorem _root_.solution {j : ℕ} (h1 : 1 ≤ j) (h2 : l = 2 → 2 ≤ j)
    (hS : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ s ∣ (u : ℤ_[l]) - 1 → u ∈ S) {b c : ℤ_[l]ˣ} (hb : b ∈ S)
    (hbj : (l : ℤ_[l]) ^ j ∣ (b : ℤ_[l]) - 1) (hcj : (l : ℤ_[l]) ^ j ∣ (c : ℤ_[l]) - 1)
    (hlt : ‖large₂ c‖ < ‖large₂ b‖) : c ∈ S := by
  have hb0 : large₂ b ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
  let t : ℤ_[l] := ⟨large₂ c / large₂ b, by
    rw [norm_div]; exact div_le_one_of_le₀ hlt.le (norm_nonneg _)⟩
  have ht := (PadicInt.norm_le_pow_iff_mem_span_pow _ s).2 (PadicInt.appr_spec s t)
  set n := t.appr s
  have hj : (l : ℤ_[l]) ^ j ∣ ((c * (b ^ n)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) - 1 := by
    have e : ((c * (b ^ n)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) - 1 =
        (((c : ℤ_[l]) - 1) - ((b : ℤ_[l]) ^ n - 1 ^ n)) * (((b ^ n)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) := by
      rw [Units.val_mul, ← Units.val_pow_eq_pow_val, one_pow]
      linear_combination (b ^ n).mul_inv
    rw [e]
    exact (dvd_sub hcj (hbj.trans (sub_dvd_pow_sub_pow _ _ _))).mul_right _
  have h3 := norm_Lg h1 h2 _ ((norm_le_iff_dvd _ _).2 hj)
  have h4 : c * (b ^ n)⁻¹ ∈ S := by
    apply hS
    rw [← norm_le_iff_dvd, ← h3, Lg_mul, Lg_inv, Lg_pow]
    have e : large₂ c + -((n : ℚ_[l]) * large₂ b) = ((t - n : ℤ_[l]) : ℚ_[l]) * large₂ b := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
      change _ = (large₂ c / large₂ b - n) * large₂ b
      field_simp
      ring
    rw [e, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((GlobalTheory.PadicLogUnits.logZl_hom l).2.2.1 _ (norm_coe_unit b))).trans ht
  have := S.mul_mem h4 (S.pow_mem hb n)
  rwa [inv_mul_cancel_right] at this
end GlobalTheory.HWL.Coord
