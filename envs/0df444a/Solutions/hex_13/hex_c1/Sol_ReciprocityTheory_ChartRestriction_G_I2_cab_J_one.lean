-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_J_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:59:57.730395+00:00
-- url     : https://prove2.me/submissions/d58890d6-48d7-4e07-9e05-e9ecd73ae71e

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Theorems.hex_5d.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_q_ge
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (P : Par X DF) {c G : ℕ} (hc : c ≤ DF) :
    (c.factorial : ℝ) * (2 / (P.q * Real.pi)) ^ c * (2 / P.q) ^ G ≤ 1 := by
  have hq2 := cab_q_ge P
  have hcq : (c : ℝ) ≤ P.q := by have := P.C4; exact_mod_cast hc.trans this
  have hqpos : (0 : ℝ) < P.q := by linarith
  have hqne : (P.q : ℝ) ≠ 0 := hqpos.ne'
  have hG : (2 / (P.q : ℝ)) ^ G ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hqpos).mpr hq2)
  have hfac : (c.factorial : ℝ) ≤ (P.q : ℝ) ^ c := by
    calc (c.factorial : ℝ) ≤ ((c ^ c : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow c
      _ = (c : ℝ) ^ c := by push_cast; ring
      _ ≤ (P.q : ℝ) ^ c := pow_le_pow_left₀ (by positivity) hcq c
  have hA : (c.factorial : ℝ) * (2 / (P.q * Real.pi)) ^ c ≤ 1 := by
    calc (c.factorial : ℝ) * (2 / (P.q * Real.pi)) ^ c ≤ (P.q : ℝ) ^ c * (2 / (P.q * Real.pi)) ^ c :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 / Real.pi) ^ c := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  calc (c.factorial : ℝ) * (2 / (P.q * Real.pi)) ^ c * (2 / P.q) ^ G ≤ 1 * 1 :=
        mul_le_mul hA hG (by positivity) (by norm_num)
    _ = 1 := one_mul 1
end ReciprocityTheory.ChartRestriction.G.I2
