-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.uIrr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:26.570823+00:00
-- url     : https://prove2.me/submissions/d2d8951d-5eec-48ab-b925-7cd048ae3aa4

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_69.hex_5a.Def_CompanionTheory_AutomorphicTheory_HarishChandraMultiplicity_HCMult
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Definitions.hex_28.hex_d2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_GrowthOfBasic
import Theorems.hex_8f.hex_09.Thm_CompanionTheory_D_gk_HC_exists_sub_B
import Theorems.hex_f1.hex_23.Thm_CompanionTheory_D_gk_HC_kavg_mem_B
import Theorems.hex_46.hex_52.Thm_CompanionTheory_HCMult_harish_chandra_multiplicity
import Theorems.hex_d0.hex_d2.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_0c.hex_fc.Thm_Formalism_MainNotions_BridgeCPX_HCAdm_of_mult
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f5.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_closure_genSub_stable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hK : KFSm) (hC : CasScal) : UIrr := by
  intro n ε H _ _ _ σ hσ hirr N hNK hNst
  have hD := isDerivedOn_smE hσ
  obtain ⟨c, hc⟩ := hC n ε H σ hσ hirr
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨S, hSf, hvS, -, hSst, -⟩ := exists_sub_B hK hσ hirr (hNK hvN)
  let V := N ⊓ S
  have hVf : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le inf_le_right
  have hVK : IsKStableSub ε (smE ε σ) V := fun a b hab w hw => ⟨hNst a b w hw.1, hSst a b hab w hw.2⟩
  have hgen : genSub (smE ε σ) V ≤ N := sInf_le ⟨inf_le_left, fun a b w hw => hNst a b w hw⟩
  set C := ((genSub (smE ε σ) V).map (smD ε σ).subtype).topologicalClosure with hCdef
  have hvC : (v : H) ∈ C := Submodule.le_topologicalClosure _
    (Submodule.mem_map_of_mem (Submodule.mem_sInf.2 fun T hT => hT.1 ⟨hvN, hvS⟩))
  have hCtop : C = ⊤ := by
    rcases hirr C (Submodule.isClosed_topologicalClosure _)
      (closure_genSub_stable hσ hD hVf hVK fun w _ => hc w) with h | h
    · exfalso
      rw [h, Submodule.mem_bot] at hvC
      exact hv0 (Subtype.ext hvC)
    · exact h
  refine Set.Subset.antisymm hNK fun u hu => ?_
  obtain ⟨e, T, he, hTf, hrange, hfix⟩ :=
    Formalism.MainNotions.BridgeCPX.HCAdm_of_mult CompanionTheory.HCMult.harish_chandra_multiplicity n ε H σ hσ hirr (u : H) hu
  set P := Formalism.MainNotions.BridgeCPX.kavg hσ he
  let NT : Submodule ℂ H := N.map (smD ε σ).subtype ⊓ T
  have : FiniteDimensional ℂ NT := Submodule.finiteDimensional_of_le inf_le_right
  have hPN : ∀ w ∈ N, P w ∈ NT := by
    intro w hw
    obtain ⟨S₁, hS₁f, hwS₁, -, hS₁st, -⟩ := exists_sub_B hK hσ hirr (hNK hw)
    let V₁ := N ⊓ S₁
    have hV₁f : FiniteDimensional ℂ V₁ := Submodule.finiteDimensional_of_le inf_le_right
    have hV₁K : IsKStableSub ε (smE ε σ) V₁ := fun a b hab x hx => ⟨hNst a b x hx.1, hS₁st a b hab x hx.2⟩
    have hKst := kStable_of_isKStableSub hσ hD V₁ hV₁f hV₁K
    let W₁ : Submodule ℂ H := V₁.map (smD ε σ).subtype
    have : FiniteDimensional ℂ W₁ := Module.Finite.map V₁ _
    have h1 : P w ∈ W₁ := kavg_mem_B hσ he W₁ fun k => by
      obtain ⟨x, hx, hxe⟩ := hKst _ k.2 w ⟨hw, hwS₁⟩
      exact ⟨x, hx, hxe⟩
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 h1
    refine ⟨Submodule.mem_map.2 ⟨x, hx.1, hxe⟩, ?_⟩
    exact hrange w
  have hclosed : IsClosed (NT : Set H) := Submodule.closed_of_finiteDimensional NT
  have hsub : (P '' ((genSub (smE ε σ) V).map (smD ε σ).subtype : Set H)) ⊆ NT := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hPN w (hgen hw)
  have huC : (u : H) ∈ closure ((genSub (smE ε σ) V).map (smD ε σ).subtype : Set H) := by
    rw [← Submodule.topologicalClosure_coe, ← hCdef, hCtop]; trivial
  have h1 : P u ∈ NT := (hclosed.closure_subset_iff.2 hsub) (image_closure_subset_closure_image P.continuous
    ⟨_, huC, rfl⟩)
  have hPu : P u = u := hfix
  rw [hPu] at h1
  obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 h1.1
  have : x = u := Subtype.ext hxe
  exact this ▸ hx
end CompanionTheory.D.gk.HC
