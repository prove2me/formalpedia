-- Prove2me | solution 1 for GlobalTheory.RightRegFund.isRightReg_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:38:46.882907+00:00
-- url     : https://prove2.me/submissions/947b8790-7ea0-4a9c-8a6e-14e36e2e1da9

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomainStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_c7.Thm_GlobalTheory_RightRegFund_ae_good
import Theorems.hex_67.hex_4e.Thm_GlobalTheory_RightRegFund_aestronglyMeasurable_comp_rep
import Theorems.hex_1d.hex_2a.Thm_GlobalTheory_RightRegFund_continuous_map
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_RightRegFund_map_mul
import Theorems.hex_31.hex_42.Thm_GlobalTheory_RightRegFund_map_one
import Theorems.hex_f9.hex_7f.Thm_GlobalTheory_RightRegFund_norm_map
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_RightRegFund_rep_mul
import Theorems.hex_29.hex_48.Thm_GlobalTheory_T_adelicUnitaryHaar_bi_invariant
import Theorems.hex_98.hex_20.Thm_GlobalTheory_T_finiteAdelicUnitary_congruenceTopology
import Theorems.hex_17.hex_7a.Thm_GlobalTheory_T_rationalUnitaryPoints_discrete_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.RightRegFund
namespace GlobalTheory.RightRegFund
theorem _root_.solution (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
    (fund : Set I.GA) (hfund : I.IsFundDom (I.muA μf) fund)
    (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)) (hR : I.IsRightReg μf fund R) :
    R 1 = 1 ∧ (∀ g h, R (g * h) = R g * R h) ∧ (∀ g F, ‖R g F‖ = ‖F‖) ∧
      (∀ F, Continuous fun g => R g F) ∧ ∀ F : I.L2 μf fund,
        (∀ᵐ y ∂(I.muA μf), ∀ γ ∈ I.GFset, I.ext F (γ * y) = I.ext F y) ∧
          AEStronglyMeasurable (I.ext F) (I.muA μf) := by
  obtain ⟨hT, hL, hS, -⟩ := GlobalTheory.T.finiteAdelicUnitary_congruenceTopology I
  obtain ⟨Γ, hΓ, hc, -, hfd⟩ := GlobalTheory.T.rationalUnitaryPoints_discrete_fundamentalDomain I
  obtain ⟨hl, hrt, -⟩ := GlobalTheory.T.adelicUnitaryHaar_bi_invariant I μf
  have hD := hfd μf fund hfund
  have : BorelSpace I.GA := inferInstance
  have : (I.muA μf).IsMulLeftInvariant := ⟨hl⟩
  have : (I.muA μf).IsMulRightInvariant := ⟨hrt⟩
  have : IsFiniteMeasureOnCompacts (I.muA μf) := by
    unfold AutInst.muA; infer_instance
  have hr : ∀ y, ∃ γ : Γ, I.rep fund y = (γ : I.GA) * y ∧ I.rep fund y ∈ fund := by
    intro y
    have h := hfund.2.1 y
    have e : I.rep fund y = h.choose * y := by
      unfold AutInst.rep; exact dif_pos h
    have hm : h.choose ∈ (Γ : Set I.GA) := by
      have k := h.choose_spec.1
      generalize h.choose = z at k ⊢
      rw [hΓ]; exact k
    exact ⟨⟨h.choose, hm⟩, e, e ▸ h.choose_spec.2⟩
  refine ⟨map_one hD hfund.1 hr hR, map_mul hD hfund.1 hr hR, norm_map hD hfund.1 hr hR,
    continuous_map hD hfund.1 hr hR, fun F => ⟨?_, ?_⟩⟩
  · refine (ae_good hD).mono fun y hy γ hγ => ?_
    have hm : γ ∈ (Γ : Set I.GA) := hΓ ▸ hγ
    unfold AutInst.ext
    rw [rep_mul hr hy ⟨γ, hm⟩]
  · exact aestronglyMeasurable_comp_rep hD hfund.1 hr (Lp.stronglyMeasurable F)
end GlobalTheory.RightRegFund
