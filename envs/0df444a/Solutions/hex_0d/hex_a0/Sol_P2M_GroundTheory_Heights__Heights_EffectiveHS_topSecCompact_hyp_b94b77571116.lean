-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_topSecCompact_hyp_b94b77571116
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:47.250142+00:00
-- url     : https://prove2.me/submissions/acaf96ff-167e-457c-90e4-06b11d0ee482

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
import Theorems.hex_22.hex_82.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
import Theorems.hex_c2.hex_50.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_lintegral_inv_one_add_sq_sq_lt_top_e38ed989e3dd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution : ∃ (F : ℕ → Fin exEmb.A.n → exEmb.U → ℂ) (C : ℝ),
    (∀ n, F n ∈ topSections exEmb.A exEmb.L₂ exEmb.L 2) ∧
    (∀ n, topNormSq exEmb.A (exEmb.wt 2) (F n) ≤ ENNReal.ofReal C) ∧ F 0 ≠ 0 := by
  have hfin : topNormSq exEmb.A (exEmb.wt 2) exOne < ⊤ := by
    change chartIntegral (flatAtlas 1) _ < ⊤
    rw [chartIntegral_flat]
    simp only [exOne, norm_one, one_pow, mul_one]
    simp only [exp_neg_wt]
    simpa using lintegral_inv_one_add_sq_sq_lt_top 2
  refine ⟨fun _ => exOne, (topNormSq exEmb.A (exEmb.wt 2) exOne).toReal,
    fun _ => mem_topSections_flat 2 (fun _ => 1) analyticOnNhd_const,
    fun _ => (ENNReal.ofReal_toReal hfin.ne).ge, fun h => ?_⟩
  have := congr_fun (congr_fun h c0) 0
  simp [exOne] at this
end GroundTheory.Heights₂.Heights.EffectiveHS
