-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.levi_combo_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:39:14.100843+00:00
-- url     : https://prove2.me/submissions/c0150b92-1b13-4196-90bb-8f34b655ca31

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_21.hex_0f.Thm_ReciprocityTheory_AnForm_P_fsGk_nonneg
import Theorems.hex_b7.hex_03.Thm_ReciprocityTheory_AnForm_P_fsGk_data
import Theorems.hex_c8.hex_a4.Thm_ReciprocityTheory_AnForm_P_combo_alg
import Theorems.hex_88.hex_4b.Thm_ReciprocityTheory_AnForm_P_two_lt_exp_one
import Theorems.hex_cb.hex_16.Thm_ReciprocityTheory_AnForm_M_projLine_leviForm_radial_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {F : (Fin 1 → ℂ) → ℝ} {y : Fin 1 → ℂ} {a b : ℝ} (ha : 1 ≤ a)
    (k j : Fin 2) (hk : k = 1 → y 0 ≠ 0) (hj : j = 1 → y 0 ≠ 0)
    (hF : ∀ᶠ w in 𝓝 y, F w = a * fsGk k (fsQ w) + b - Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)))
    (v : Fin 1 → ℂ) : 0 ≤ levi F y v := by
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = ‖y 0‖ ^ 2 := ⟨_, rfl⟩
  have hq : 0 ≤ q := by
    rw [hq_def]
    positivity
  have hkq : k = 1 → 0 < q := fun h => by
    rw [hq_def]
    exact pow_pos (norm_pos_iff.mpr (hk h)) 2
  have hjq : j = 1 → 0 < q := fun h => by
    rw [hq_def]
    exact pow_pos (norm_pos_iff.mpr (hj h)) 2
  obtain ⟨Gk', Gk'', hkd, hkd2, hkid⟩ := fsGk_data k hq hkq
  obtain ⟨Gj', Gj'', hjd, hjd2, hjid⟩ := fsGk_data j hq hjq
  have hR : 2 < Real.exp 1 + 2 * fsGk j q := by
    have h1 := fsGk_nonneg j hq hjq
    have h2 := two_lt_exp_one
    linarith
  have hR0 : (0 : ℝ) < Real.exp 1 + 2 * fsGk j q := by linarith
  have hdj : HasDerivAt (fun t => Real.exp 1 + 2 * fsGk j t) (2 * Gj' q) q :=
    (hjd.self_of_nhds.const_mul 2).const_add _
  have hpos_ev : ∀ᶠ t in 𝓝 q, 0 < Real.exp 1 + 2 * fsGk j t :=
    hdj.continuousAt.eventually (lt_mem_nhds hR0)
  have hG : ∀ᶠ t in 𝓝 q,
      HasDerivAt (fun t => a * fsGk k t + b - Real.log (Real.exp 1 + 2 * fsGk j t))
        (a * Gk' t - 2 * Gj' t / (Real.exp 1 + 2 * fsGk j t)) t := by
    filter_upwards [hkd, hjd, hpos_ev] with t h1 h2 h3
    exact ((h1.const_mul a).add_const b).sub (((h2.const_mul 2).const_add _).log h3.ne')
  have hG2 : HasDerivAt (fun t => a * Gk' t - 2 * Gj' t / (Real.exp 1 + 2 * fsGk j t))
      (a * Gk'' - (2 * Gj'' * (Real.exp 1 + 2 * fsGk j q) - 2 * Gj' q * (2 * Gj' q)) /
        (Real.exp 1 + 2 * fsGk j q) ^ 2) q :=
    (hkd2.const_mul a).sub ((hjd2.const_mul 2).div hdj hR0.ne')
  have hκ : (0 : ℝ) ≤ 1 / (2 * (1 + q) ^ 2) := by positivity
  have hnn := combo_alg hR ha hq hκ hkid hjid
  subst hq_def
  exact projLine_leviForm_radial_nonneg (hF.mono fun w hw => by rw [hw]; rfl) hG hG2 hnn v
end ReciprocityTheory.AnForm.P
