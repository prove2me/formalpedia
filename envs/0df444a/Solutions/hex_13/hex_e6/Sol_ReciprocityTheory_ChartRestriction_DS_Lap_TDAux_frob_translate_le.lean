-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.frob_translate_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:27:56.478499+00:00
-- url     : https://prove2.me/submissions/9a0b67cd-b024-40f4-973c-13833a6e2c3b

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_3e.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_mul_le
import Theorems.hex_e1.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_pos
import Theorems.hex_a6.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_n_pos
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem
import Theorems.hex_c1.hex_bd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_mul_inv_self__5195b2e4b13c
import Theorems.hex_0f.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {a : ℝ} (ha : 0 ≤ a) {x₀ g : Mat k r} (hx₀ : Formalism.REAL.inUJ ε x₀)
    (hg : Formalism.REAL.inUJ ε g) : frob (x₀⁻¹ * g) ^ (-a) ≤ frob x₀ ^ a * frob g ^ (-a) := by
  have hy := Formalism.REAL.indefinite_unitary_mul_mem ε (inv_mem hx₀) hg
  have hp := frob_pos n_pos hy
  have hq := frob_pos n_pos hx₀
  have hG := frob_pos n_pos hg
  have hle : frob g ≤ frob x₀ * frob (x₀⁻¹ * g) := by
    have e : g = x₀ * (x₀⁻¹ * g) := by rw [← Matrix.mul_assoc, mul_inv_self' hx₀, Matrix.one_mul]
    conv_lhs => rw [e]
    exact frob_mul_le _ _
  have h1 : frob g / frob x₀ ≤ frob (x₀⁻¹ * g) := by
    rw [div_le_iff₀ hq]; linarith
  have h2 := Real.rpow_le_rpow_of_nonpos (div_pos hG hq) h1 (neg_nonpos.mpr ha)
  rw [Real.div_rpow hG.le hq.le, Real.rpow_neg hq.le, div_inv_eq_mul] at h2
  rwa [mul_comm (frob x₀ ^ a)]
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
