-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.cubic_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:50.662975+00:00
-- url     : https://prove2.me/submissions/75efd2bd-d881-4b54-9290-c7dd903c1d55

import Mathlib
import Definitions.hex_2d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorBasic
import Definitions.hex_50.hex_76.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorHensel
import Definitions.hex_24.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorSub
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {C : Type} [NormedField C] [IsUltrametricDist C] {x a p q : C} (hx : ‖x‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hxa : ‖x - a‖ < 1) :
    ‖(a ^ 3 + p * a + q) - (x ^ 3 + p * x + q)‖ < 1 := by
  have e : (a ^ 3 + p * a + q) - (x ^ 3 + p * x + q) = (a - x) * (a ^ 2 + a * x + x ^ 2 + p) := by ring
  rw [e, norm_mul]
  have h1 : ‖a ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
  have h2 : ‖a * x‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hx
  have h3 : ‖x ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hb : ‖a ^ 2 + a * x + x ^ 2 + p‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) hp)
  rw [norm_sub_rev] at hxa
  calc ‖a - x‖ * ‖a ^ 2 + a * x + x ^ 2 + p‖ ≤ ‖a - x‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hxa
end ReciprocityTheory.ChartRestriction.L1
