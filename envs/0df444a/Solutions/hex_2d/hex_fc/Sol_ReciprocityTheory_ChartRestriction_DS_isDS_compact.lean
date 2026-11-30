-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isDS_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:23:43.950278+00:00
-- url     : https://prove2.me/submissions/0f76a14f-3046-4eff-a40f-7e2e579766da

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_92.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_RhoEqRhoCAddRhoN
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Theorems.hex_b5.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_eps_eq
import Theorems.hex_19.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_inUJ_Kset
import Theorems.hex_e5.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_set_eq
import Theorems.hex_83.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_compact
import Theorems.hex_9c.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_casimir
import Theorems.hex_c3.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_casU
import Theorems.hex_68.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_cmpt_lowK_add_rho
import Theorems.hex_f6.hex_66.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero
import Theorems.hex_8b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_weight_le
import Theorems.hex_11.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepSig_toMK
import Theorems.hex_67.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_isURepOn
import Theorems.hex_75.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_wt_w
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_1a.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_cdom_antisymm
import Theorems.hex_86.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_memLp_muG_of_haar
import Theorems.hex_77.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_mir_Kset_eq
import Theorems.hex_cc.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_mir_lowK_eq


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
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hpq : pOf ε = 0 ∨ qOf ε = 0)
    (hlam : S7.IsHCParam lam) (T : S7.KType ε (lowK ε lam)) :
    ∃ σ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V), Formalism.MainNotions.S.IsDS ε lam σ ∧ CasOnSmooth ε lam σ ∧
      ∀ k : S7.KG ε, σ (S7.toMK k) = T.op k := by
  have he := cmpt_eps_eq hpq
  have hset := cmpt_set_eq he
  have hU := HW.torep_isURepOn T
  have hΛ : Formalism.QuantumDeterminants.lowK ε lam = lowK ε lam := mir_lowK_eq ε lam
  have hKT : Formalism.MainNotions.S.IsKTypeOf ε (HW.torepSig T) (lowK ε lam) ⊤ := by
    refine ⟨inferInstance, fun g _ v _ => Submodule.mem_top, ?_,
      ⟨T.w, Submodule.mem_top, HW.KType.w_ne_zero T, HW.torep_wt_w T⟩, ?_⟩
    · intro S' _ hS'
      exact T.irred S' (fun k v hv => by
        have := hS' (S7.toMK k) k.2 v hv
        rwa [HW.torepSig_toMK] at this)
    · intro μ v _ hv hwt
      obtain ⟨c, hc, he'⟩ := HW.KType.weight_le T hv (HW.torep_dτ_of_wt T hwt)
      exact ⟨c, hc, he'⟩
  refine ⟨HW.torepSig T, ?_, ?_, fun k => HW.torepSig_toMK T k⟩
  · unfold Formalism.MainNotions.S.IsDS
    refine ⟨inferInstance, nontrivial_of_ne T.w 0 (HW.KType.w_ne_zero T), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hset]; exact hU
    · intro S _ hS
      exact T.irred S (fun k v hv => by
        have := hS (S7.toMK k) (by rw [hset]; exact k.2) v hv
        rwa [HW.torepSig_toMK] at this)
    · intro v w
      have := cmpt_compact he
      exact memLp_muG_of_haar ε (fun g => ⟪w, HW.torepSig T g v⟫_ℂ) 2 (fun μ _ => by
        have hmK : ∀ g : S7.UJ ε, S7.toM g ∈ Formalism.REAL.Kset ε := fun g => by
          rw [mir_Kset_eq]; exact cmpt_inUJ_Kset he g.2
        have hc : Continuous (fun g : S7.UJ ε => ⟪w, HW.torepSig T (S7.toM g) v⟫_ℂ) :=
          continuous_const.inner ((hU.2.2 v).comp_continuous (S7.continuous_toM ε) hmK)
        refine MemLp.of_bound hc.aestronglyMeasurable (‖w‖ * ‖v‖)
          (Filter.Eventually.of_forall fun g => ?_)
        calc ‖⟪w, HW.torepSig T (S7.toM g) v⟫_ℂ‖ ≤ ‖w‖ * ‖HW.torepSig T (S7.toM g) v‖ :=
              norm_inner_le_norm _ _
          _ = ‖w‖ * ‖v‖ := by rw [hU.2.1 _ (hmK g) v])
    · exact ⟨⊤, by rw [hΛ]; exact hKT⟩
    · intro μ S hS
      rw [hΛ]
      obtain ⟨_, hK, _, ⟨v, hvS, hv0, hvwt⟩, hdom⟩ := hS
      have hStop : S = ⊤ := by
        rcases T.irred S (fun k x hx => by
          have := hK (S7.toMK k) k.2 x hx
          rwa [HW.torepSig_toMK] at this) with h | h
        · exfalso
          rw [h, Submodule.mem_bot] at hvS
          exact hv0 hvS
        · exact h
      have h1 : Formalism.MainNotions.S.CDom ε μ (lowK ε lam) := hKT.2.2.2.2 μ v Submodule.mem_top hv0 hvwt
      have h2 : Formalism.MainNotions.S.CDom ε (lowK ε lam) μ :=
        hdom _ T.w (by rw [hStop]; exact Submodule.mem_top) (HW.KType.w_ne_zero T) (HW.torep_wt_w T)
      exact le_of_eq (by rw [cdom_antisymm ε h1 h2])
  · intro v _
    rw [cmpt_casU T he, cmpt_casimir T he, cmpt_lowK_add_rho he]
    rfl
end ReciprocityTheory.ChartRestriction.DS
