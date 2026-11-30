-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:44:25.63989+00:00
-- url     : https://prove2.me/submissions/2ce0e58d-0d25-4426-8ff4-3bb803737849

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Theorems.hex_bb.hex_38.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_ann_sup_le_quot
import Theorems.hex_44.hex_f8.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_mono_ideal
import Theorems.hex_0f.hex_18.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_dimLT_mono
import Theorems.hex_75.hex_44.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_self_isGr
import Theorems.hex_4d.hex_7a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_isHomSub_of_hom
import Theorems.hex_f2.hex_bb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_le_ann_quo
import Theorems.hex_ae.hex_10.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_dev_reduce
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_prime_step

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
open Formalism.MainNotions.V.Pf.V2.Calc.E4
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (hGr : RuleGr) (hIrr : RuleIrr) (hIso : RuleIso) (hShift : RuleShift)
    (hNzd : RuleNzd) (hE1 : EulerAdditivityExactSequence) (hDev : RuleDev) {P : ℤ → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (c : ℕ)
    (hbase : ∀ (k : ℕ) (X : HidaSetting k) (𝔮 : Ideal X.R), IsRel X.𝒜 𝔮 → DimLT X.𝒜 c 𝔮 →
      ∀ m, P (chi [] ((GMod.self X.𝒜).quo 𝔮) m))
    (k : ℕ) (X : HidaSetting k) (ts : List (Deg k × X.R)) : ∀ (F : X.Mod), Valid X.𝒜 ts →
    F.IsGr X.𝒜 → admitted X.𝒜 ts F.Ann → DimLT X.𝒜 (ts.length + c) F.Ann →
    ∀ᶠ m in atTop, P (chi ts F m) := by
  induction ts with
  | nil =>
    intro F hv hF hA hD
    refine dev_reduce hGr hIrr hIso hShift hE1 hDev h0 hadd X [] F hv hF hA fun 𝔮 hq hle => ?_
    have hD' : DimLT X.𝒜 c F.Ann := by simpa using hD
    exact Eventually.of_forall (hbase k X 𝔮 hq (dimLT_mono X.𝒜 hle hD'))
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F hv hF hA hD
    refine dev_reduce hGr hIrr hIso hShift hE1 hDev h0 hadd X _ F hv hF hA fun 𝔮 hq hle => ?_
    obtain ⟨σ, hσ, hn, hAσ, hev⟩ :=
      prime_step hGr hIso hNzd hE1 X 𝔮 hq d s ts hv (admissible_mono_ideal X.𝒜 hle hA)
    have hD' : DimLT X.𝒜 (ts.length + c + 1) F.Ann := by
      have : ((d, s) :: ts).length + c = ts.length + c + 1 := by
        rw [List.length_cons]; omega
      rwa [this] at hD
    have hDσ : DimLT X.𝒜 (ts.length + c) (𝔮 ⊔ Ideal.span {σ}) := hD' 𝔮 hq hle d σ hσ hn
    have g0 : ((GMod.self X.𝒜).quo 𝔮).IsGr X.𝒜 :=
      ((hGr k X _ (self_isGr X.𝒜)).1 𝔮 (isHomSub_of_hom X.𝒜 hq.hom)).2
    have hle' : 𝔮 ⊔ Ideal.span {σ} ≤ (((GMod.self X.𝒜).quo 𝔮).quot σ).Ann :=
      (sup_le_sup_right (le_ann_quo X.𝒜 𝔮) _).trans (ann_sup_le_quot _ σ)
    have := ih (((GMod.self X.𝒜).quo 𝔮).quot σ) (fun p hp => hv p (List.mem_cons_of_mem _ hp))
      ((hGr k X _ g0).2.2 d σ hσ).1 (admissible_mono_ideal X.𝒜 hle' hAσ) (dimLT_mono X.𝒜 hle' hDσ)
    filter_upwards [hev, this] with m a b
    rw [a]
    exact b
end Formalism.MainNotions.V.Pf.V2.Calc.E4
