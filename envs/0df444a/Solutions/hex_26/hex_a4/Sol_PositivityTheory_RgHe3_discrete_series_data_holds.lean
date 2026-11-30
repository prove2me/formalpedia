-- Prove2me | solution 1 for PositivityTheory.RgHe3.discrete_series_data_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T17:01:21.842833+00:00
-- url     : https://prove2.me/submissions/e58f7eee-b13c-4acf-93f4-6b5eedeffdd9

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_ef.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_DiscreteSeriesData_DiscreteSeriesDataHolds
import Theorems.hex_53.hex_ed.Thm_PositivityTheory_RgHe3_DiscreteSeriesData_npq_le
import Theorems.hex_29.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_closGen_eq_top
import Theorems.hex_72.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_G2_isDS_props_of_gap
import Theorems.hex_d3.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_kStable
import Theorems.hex_23.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_casU_eq_casimir
import Theorems.hex_42.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_closGen_eq_top
import Theorems.hex_60.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isKHWVec_of_isKTypeOf
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_b0.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_genSub_eq_iSup_layer
import Theorems.hex_30.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_props_of_gap
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open DiscreteSeriesData
namespace PositivityTheory.RgHe3
theorem _root_.solution : DSData := by
  intro n ε H i1 i2 i3 π hU lam h hHC hgap hh hDS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlt : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h := by
    linarith [npq_le ε]
  obtain ⟨hCas, -, -, hSm, -⟩ :=
    ReciprocityTheory.ChartRestriction.DS.isDS_props_of_gap n ε lam hHC h hgap hlt H π hDS
  have hD := isDerivedOn_smE (ε := ε) (σ := π) hU
  have hmemD : ∀ v : H, v ∈ smD ε π ↔ IsSmoothVecU ε π v := fun v =>
    (exists_smoothDerived ε π).choose_spec.choose_spec.1 v
  have part1 : ∀ x : smD ε π, casimir (smE ε π) x = ((casVal lam : ℝ) : ℂ) • x := by
    intro x
    apply Subtype.ext
    rw [← casU_eq_casimir hD x, Submodule.coe_smul]
    exact hCas x ((hmemD x).1 x.2)
  obtain ⟨S, hS⟩ := hDS.2.2.2.2.2.1
  have hSle : S ≤ smD ε π := fun v hv => (hmemD v).2 (hSm S hS.1 hS.2.1 v hv)
  obtain ⟨w, hwS, hw0, hw⟩ := exists_isKHWVec_of_isKTypeOf hU hD hS hSle
  refine ⟨part1, ?_, ?_⟩
  · refine ⟨((‖w‖ : ℂ))⁻¹ • w, norm_smul_inv_norm hw0, ?_, ?_⟩
    · intro a
      rw [LinearMap.map_smul, hw.1 a, smul_comm]
      rfl
    · intro a b hab he
      rw [LinearMap.map_smul, hw.2 a b hab he, smul_zero]
  · let V : Submodule ℂ (smD ε π) := S.comap (smD ε π).subtype
    haveI : FiniteDimensional ℂ S := hS.1
    have hmapV : V.map (smD ε π).subtype = S := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr hSle
    have hVfd : FiniteDimensional ℂ V := by
      haveI hV : FiniteDimensional ℂ (V.map (smD ε π).subtype) := by
        rw [hmapV]
        infer_instance
      exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) V).symm.finiteDimensional
    have hVk : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ u ∈ V, (u : H) = π k v := by
      intro k hk v hv
      refine ⟨⟨π k v, hD.kStable k hk v v.2⟩, ?_, rfl⟩
      exact hS.2.1 k hk v hv
    have hVks : IsKStableSub ε (smE ε π) V := isKStableSub_of_kStable hU hD V hVfd hVk
    have hwV : w ∈ V := hwS
    have hirr : IsKIrrHW ε (smE ε π) (lowK ε lam) V := by
      refine ⟨hVfd, hVks, ?_, w, hwV, hw0, hw⟩
      intro S' hS'le hS'ks
      have hS'fd : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hS'le
      have hS'k := kStable_of_isKStableSub hU hD S' hS'fd hS'ks
      have hle : S'.map (smD ε π).subtype ≤ S := by
        rw [← hmapV]
        exact Submodule.map_mono hS'le
      have hst : Formalism.MainNotions.S.IsKStableOn ε π (S'.map (smD ε π).subtype) := by
        rintro g hg _ ⟨v, hv, rfl⟩
        obtain ⟨u, hu, hue⟩ := hS'k g hg v hv
        exact ⟨u, hu, hue⟩
      rcases hS.2.2.1 _ hle hst with h0 | h1
      · left
        apply Submodule.map_injective_of_injective (Submodule.injective_subtype (smD ε π))
        rw [h0, Submodule.map_bot]
      · right
        apply Submodule.map_injective_of_injective (Submodule.injective_subtype (smD ε π))
        rw [h1, hmapV]
    have hstd : ReciprocityTheory.ChartRestriction.DS.G2.StdGap ε lam :=
      ⟨hHC.1, h, hgap, by linarith [pow_nonneg hn0 3]⟩
    have hTop := ReciprocityTheory.ChartRestriction.DS.G2.data_closGen_eq_top hstd hU hD hirr
      (fun v _ => part1 v) hVk hDS.2.2.2.1 (fun hb => hw0 ((Submodule.eq_bot_iff V).1 hb w hwV))
    intro x δ hδ
    have hx : x ∈ closGen (smE ε π) V := by
      rw [hTop]
      trivial
    rw [closGen, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx δ hδ
    obtain ⟨f, hf, rfl⟩ := hy
    refine ⟨f, ?_, ?_⟩
    · rw [SetLike.mem_coe, genSub_eq_iSup_layer hD.glRep hVks,
        Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun k l hkl => layer_mono hkl)] at hf
      obtain ⟨k, hk⟩ := hf
      exact ⟨layer ε (smE ε π) V k, finiteDimensional_layer hVfd k, layer_kStable hD.glRep hVks k, hk⟩
    · rw [← dist_eq_norm]
      exact hxy
end PositivityTheory.RgHe3
