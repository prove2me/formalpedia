-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdU_lintegral_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:38.705136+00:00
-- url     : https://prove2.me/submissions/3163e3f8-b7cf-42e5-9c6b-b0615fc8ac45

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
import Theorems.hex_4c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_wab_zero_pos
import Theorems.hex_ae.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_exp_neg_quadratic_eq_prod
import Theorems.hex_2b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integrable_prod_gauss
import Theorems.hex_c2.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integral_prod_gauss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) :
    ∫⁻ y : PCoord ε → ℂ, ENNReal.ofReal (Real.exp (-Qf (0 : Fin n → ℝ) y)) = ENNReal.ofReal (PiW ε 0) := by
  have hb : ∀ ab : PCoord ε, 0 < wab (0 : Fin n → ℝ) ab.1.1 ab.1.2 :=
    fun ab => fdU_wab_zero_pos ab
  have hint : Integrable (fun y : PCoord ε → ℂ => Real.exp (-Qf (0 : Fin n → ℝ) y)) := by
    simp_rw [exp_neg_quadratic_eq_prod]
    exact fdU_integrable_prod_gauss _ hb
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => (Real.exp_pos _).le)]
  congr 1
  simp_rw [exp_neg_quadratic_eq_prod]
  rw [fdU_integral_prod_gauss _ hb]
  rfl
end ReciprocityTheory.ChartRestriction.DS
