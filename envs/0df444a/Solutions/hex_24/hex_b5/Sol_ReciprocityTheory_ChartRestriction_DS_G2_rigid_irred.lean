-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.rigid_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:14:18.888128+00:00
-- url     : https://prove2.me/submissions/0e50d2e1-4ab0-485c-9fb0-3f07a80e34e4

import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_7e.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_LayerBound
import Definitions.hex_2f.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_BochIneq
import Definitions.hex_47.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpSlotBound
import Definitions.hex_9f.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_NcVOneDecomp
import Definitions.hex_36.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CrossOpEigGap
import Definitions.hex_07.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_Numerics
import Definitions.hex_00.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_KhwEqZeroSharp
import Definitions.hex_fd.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_MultOne
import Definitions.hex_de.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RigidOrth
import Definitions.hex_6a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_RorthFunctionalEqZero
import Definitions.hex_f4.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_RigidityG2_ClosGenStable
import Theorems.hex_df.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_G2_rigid_multOne
import Theorems.hex_38.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_E_mem
import Theorems.hex_af.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_K_inv
import Theorems.hex_f3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_K_mem_UJ
import Theorems.hex_c7.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_closGen_le
import Theorems.hex_91.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_inv_mem_UJ
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_mem_closGen
import Theorems.hex_50.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_orth_stable
import Theorems.hex_24.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_proj_comm
import Theorems.hex_50.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_rigid_multOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε : Fin n → Bool} {lam : Fin n → ℝ} (hgap : StdGap ε lam)
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D} (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v)
    (S : Submodule ℂ H) (hS : S ≤ closGen E V) (hSc : IsClosed (S : Set H))
    (hSG : ∀ g ∈ UJset ε, ∀ x ∈ S, σ g x ∈ S) :
    S = ⊥ ∨ S = closGen E V := by
  classical
  have : CompleteSpace S := hSc.completeSpace_coe
  have : FiniteDimensional ℂ V := hV.1
  set VH : Submodule ℂ H := V.map D.subtype with hVH
  have : FiniteDimensional ℂ VH := inferInstance
  have : CompleteSpace VH := FiniteDimensional.complete ℂ VH
  have hSo : ∀ g ∈ UJset ε, ∀ x ∈ Sᗮ, σ g x ∈ Sᗮ := by
    intro g hg
    obtain ⟨g', hg', hgg⟩ := UnitaryGroupOfForm.inv_mem_UJ hg
    exact UnitaryGroupOfForm.orth_stable hσ hg hg' hgg S (hSG g' hg')
  have hVHK : ∀ k ∈ Kset ε, ∀ x ∈ VH, σ k x ∈ VH := by
    rintro k hk x ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hVK k hk v hv
    exact ⟨w, hw, hw'⟩
  have hVHo : ∀ k ∈ Kset ε, ∀ x ∈ VHᗮ, σ k x ∈ VHᗮ := by
    intro k hk
    obtain ⟨hk', hkk⟩ := UnitaryGroupOfForm.K_inv hk
    exact UnitaryGroupOfForm.orth_stable hσ (UnitaryGroupOfForm.K_mem_UJ hk) (UnitaryGroupOfForm.K_mem_UJ hk') hkk VH (hVHK _ hk')
  set S' : Submodule ℂ D := V ⊓ (Sᗮ).comap D.subtype with hS'
  have hS'K : IsKStableSub ε E S' := by
    intro a b hab v hv
    exact ⟨hV.2.1 a b hab v hv.1,
      UnitaryGroupOfForm.E_mem hD Sᗮ (Submodule.isClosed_orthogonal S) hSo a b v hv.2⟩
  rcases hV.2.2.1 S' inf_le_left hS'K with h0 | hV'
  · right
    refine le_antisymm hS (UnitaryGroupOfForm.closGen_le hD S hSc hSG V ?_)
    set P := S.starProjection with hP
    set Q := VH.starProjection with hQ
    let j' : V →ₗ[ℂ] H :=
      (((ContinuousLinearMap.id ℂ H - Q).comp P).toLinearMap).comp (D.subtype.comp V.subtype)
    have hj'v : ∀ v : V, j' v = P ((v : D) : H) - Q (P ((v : D) : H)) := fun v => rfl
    have hj'0 : j' = 0 := by
      refine rigid_multOne hgap hσ hD hV hc hVK j' ?_ ?_ ?_
      · intro k hk v w hvw
        have hkU := UnitaryGroupOfForm.K_mem_UJ hk
        rw [hj'v, hj'v, hvw, UnitaryGroupOfForm.proj_comm S (σ k) (hSG k hkU) (hSo k hkU),
          UnitaryGroupOfForm.proj_comm VH (σ k) (hVHK k hk) (hVHo k hk), map_sub]
      · intro v
        rw [hj'v]
        refine Submodule.sub_mem _ (hS (S.starProjection_apply_mem _)) ?_
        obtain ⟨y, hy, e⟩ := VH.starProjection_apply_mem (P ((v : D) : H))
        rw [← e]
        exact UnitaryGroupOfForm.mem_closGen V y hy
      · intro v v'
        rw [hj'v]
        exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem v.2)
          (VH.sub_starProjection_mem_orthogonal _)
    intro v hv
    have h1 : P (v : H) - Q (P (v : H)) = 0 := by
      rw [← hj'v ⟨v, hv⟩, hj'0]; rfl
    have h2 : P (v : H) ∈ VH := by
      rw [sub_eq_zero] at h1
      rw [h1]
      exact VH.starProjection_apply_mem _
    obtain ⟨y, hy, hyv⟩ := h2
    have hyv' : (y : H) = P (v : H) := hyv
    have hvy : v - y ∈ S' := by
      refine ⟨V.sub_mem hv hy, ?_⟩
      show ((v - y : D) : H) ∈ Sᗮ
      rw [Submodule.coe_sub, hyv']
      exact S.sub_starProjection_mem_orthogonal _
    rw [h0, Submodule.mem_bot, sub_eq_zero] at hvy
    rw [hvy, hyv']
    exact S.starProjection_apply_mem _
  · left
    have hle : closGen E V ≤ Sᗮ :=
      UnitaryGroupOfForm.closGen_le hD Sᗮ (Submodule.isClosed_orthogonal S) hSo V
        (fun v hv => (show v ∈ S' by rw [hV']; exact hv).2)
    rw [eq_bot_iff, ← Submodule.inf_orthogonal_eq_bot S]
    exact le_inf le_rfl (hS.trans hle)
end ReciprocityTheory.ChartRestriction.DS.G2
