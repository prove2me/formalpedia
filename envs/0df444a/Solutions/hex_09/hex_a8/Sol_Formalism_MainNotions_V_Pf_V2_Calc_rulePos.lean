-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.rulePos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:27:54.060271+00:00
-- url     : https://prove2.me/submissions/21ebb8c7-6e24-40b9-b77f-f73d760eb537

import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Definitions.hex_da.hex_13.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIrr
import Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
import Definitions.hex_7a.hex_4c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleNzd
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Definitions.hex_e8.hex_de.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RulePos
import Theorems.hex_0a.hex_47.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Pos_e1
import Theorems.hex_27.hex_c2.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Pos_dev
import Theorems.hex_44.hex_f8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_mono_ideal
import Theorems.hex_bb.hex_38.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ann_sup_le_quot
import Theorems.hex_ae.hex_10.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_dev_reduce
import Theorems.hex_4d.hex_7a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_isHomSub_of_hom
import Theorems.hex_f2.hex_bb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_le_ann_quo
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_prime_step
import Theorems.hex_75.hex_44.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_self_isGr
import Theorems.hex_61.hex_5d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleGr
import Theorems.hex_d5.hex_12.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleIrr
import Theorems.hex_01.hex_18.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleIso
import Theorems.hex_15.hex_88.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleNzd
import Theorems.hex_2f.hex_fc.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleShift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open E4
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RulePos := by
  intro k X ts
  induction ts with
  | nil =>
    intro F _ _ _
    exact Eventually.of_forall fun m => Int.natCast_nonneg _
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F hv hF hA
    refine dev_reduce ruleGr ruleIrr ruleIso ruleShift Pos.e1 Pos.dev (P := fun a => 0 ≤ a) le_rfl
      (fun a b ha hb => add_nonneg ha hb) X _ F hv hF hA fun 𝔮 hq hle => ?_
    obtain ⟨σ, hσ, hn, hAσ, hev⟩ :=
      prime_step ruleGr ruleIso ruleNzd Pos.e1 X 𝔮 hq d s ts hv (admissible_mono_ideal X.𝒜 hle hA)
    have g0 : ((GMod.self X.𝒜).quo 𝔮).IsGr X.𝒜 :=
      ((ruleGr k X _ (self_isGr X.𝒜)).1 𝔮 (isHomSub_of_hom X.𝒜 hq.hom)).2
    have hle' : 𝔮 ⊔ Ideal.span {σ} ≤ (((GMod.self X.𝒜).quo 𝔮).quot σ).Ann :=
      (sup_le_sup_right (le_ann_quo X.𝒜 𝔮) _).trans (ann_sup_le_quot _ σ)
    have := ih (((GMod.self X.𝒜).quo 𝔮).quot σ) (fun p hp => hv p (List.mem_cons_of_mem _ hp))
      ((ruleGr k X _ g0).2.2 d σ hσ).1 (admissible_mono_ideal X.𝒜 hle' hAσ)
    filter_upwards [hev, this] with m a b
    rw [a]
    exact b
end Formalism.MainNotions.V.Pf.V2.Calc
