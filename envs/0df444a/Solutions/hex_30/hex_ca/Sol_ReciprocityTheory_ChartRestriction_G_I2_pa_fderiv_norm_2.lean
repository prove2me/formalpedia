-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.pa_fderiv_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:10.187384+00:00
-- url     : https://prove2.me/submissions/11402ad6-3144-431b-a334-71bad68d733f

import Definitions.hex_8f.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAB
import Definitions.hex_de.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RCauchy
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Theorems.hex_08.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_opNorm_le
import Theorems.hex_1a.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_fderiv_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex Metric
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {κ : Type} (G : κ → EuclideanSpace ℂ ι → ℂ) (hG : ∀ k, Differentiable ℂ (G k))
    (R : ℝ) (u : κ → ℝ) (hu : ∀ k v, ‖v‖ ≤ R + 1 → ‖G k v‖ ≤ u k) :
    ∀ k y, ‖y‖ ≤ R → ‖fderiv ℂ (G k) y‖ ≤ Fintype.card ι * u k := by
  intro k y hy
  calc ‖fderiv ℂ (G k) y‖ ≤ ∑ j, ‖fderiv ℂ (G k) y (EuclideanSpace.single j 1)‖ := pa_opNorm_le _
    _ ≤ ∑ _j : ι, u k := Finset.sum_le_sum fun j _ => pa_fderiv_bound G hG R u hu j k y hy
    _ = Fintype.card ι * u k := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end ReciprocityTheory.ChartRestriction.G.I2
