-- Prove2me | solution 1 for ReciprocityTheory.AnForm.A.log_norm_integral_formula_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:12.303562+00:00
-- url     : https://prove2.me/submissions/e80dc7f4-20a1-4b27-8b24-8d5b51b50623

import Definitions.hex_66.hex_7b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenOfPoincareLelongHyperplane
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
import Definitions.hex_ac.hex_84.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_GreenCoord
import Definitions.hex_31.hex_2a.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HasCompactSupportCompHypInclAt
import Definitions.hex_30.hex_78.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ProjectiveLineZeroFormHolds
import Theorems.hex_f8.hex_f9.Thm_ReciprocityTheory_AnForm_A_log_norm_integral_formula
import Theorems.hex_51.hex_29.Thm_ReciprocityTheory_AnForm_A_ae_coord_ne_zero
import Theorems.hex_a2.hex_1d.Thm_ReciprocityTheory_AnForm_A_maDens_cons_eq_zero
import Theorems.hex_e3.hex_fe.Thm_ReciprocityTheory_AnForm_A_unit_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Filter Topology
namespace ReciprocityTheory.AnForm.A
theorem _root_.solution : PoincareLelongUnitPower := by
  intro n m U v φ u hp hu hu0
  obtain ⟨-, -, -, hsub, -⟩ := id hp
  obtain ⟨hI1, -, hE1⟩ := log_norm_integral_formula n U v φ hp
  obtain ⟨hI2, hE2⟩ := unit_part hp hu hu0
  have hae : (fun z : Fin (n + 1) → ℂ => Real.log ‖z 0 ^ m * u z‖ * densV v φ z) =ᵐ[volume]
      fun z => (m : ℝ) * (Real.log ‖z 0‖ * densV v φ z) + Real.log ‖u z‖ * densV v φ z := by
    filter_upwards [ae_coord_ne_zero (0 : Fin (n + 1))] with z hz
    by_cases hzv : z ∈ tsupport v
    · have huz : u z ≠ 0 := hu0 z (hsub hzv)
      rw [norm_mul, norm_zpow, Real.log_mul (zpow_ne_zero _ (norm_ne_zero_iff.mpr hz))
        (norm_ne_zero_iff.mpr huz), Real.log_zpow]
      ring
    · have h0 : densV v φ z = 0 := maDens_cons_eq_zero φ hzv
      rw [h0]
      ring
  refine ⟨((hI1.const_mul (m : ℝ)).add hI2).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add (hI1.const_mul _) hI2]
  first
    | rw [integral_const_mul]
    | rw [integral_mul_left]
  rw [hE1, hE2, add_zero]
end ReciprocityTheory.AnForm.A
