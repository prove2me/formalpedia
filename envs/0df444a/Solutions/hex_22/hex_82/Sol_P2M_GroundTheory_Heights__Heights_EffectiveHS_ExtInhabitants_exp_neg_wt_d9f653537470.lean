-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_exp_neg_wt_d9f653537470
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:09.704828+00:00
-- url     : https://prove2.me/submissions/6d03b5e6-68ef-4ab9-a148-9cc9c60fb471

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt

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
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
theorem _root_.solution (m : ℕ) (y : Fin 1 → ℂ) :
    Real.exp (-exEmb.wt m c0 y) = ((1 + ‖y 0‖ ^ 2) ^ m)⁻¹ := by
  have he : ∑ k : Fin 2, ‖exE k c0 y‖ ^ 2 = 1 + ‖y 0‖ ^ 2 := by
    simp [exE, Fin.sum_univ_two]
  have he₂ : ∑ k : Fin 1, ‖exE₂ k c0 y‖ ^ 2 = 1 := by simp [exE₂]
  simp only [EmbDatum.wt, fsWeight]
  change Real.exp (-(Real.log (∑ k : Fin 1, ‖exE₂ k c0 y‖ ^ 2) +
    (m : ℝ) * Real.log (∑ k : Fin 2, ‖exE k c0 y‖ ^ 2))) = _
  rw [he, he₂, Real.log_one, zero_add, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by positivity)]
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
