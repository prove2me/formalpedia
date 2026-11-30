-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_khw_genSub_of_kType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:37.450168+00:00
-- url     : https://prove2.me/submissions/c92db03e-e3bd-4efa-82e4-342ae8a23abb

import Definitions.hex_c7.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeWt
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_34.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeHW
import Definitions.hex_d1.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeKType
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_dc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_RigidUniversal
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_12.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IrredA
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Theorems.hex_19.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_kType_map_of_inj
import Theorems.hex_af.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_K_inv
import Theorems.hex_f3.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_K_mem_UJ
import Theorems.hex_50.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_orth_stable
import Theorems.hex_24.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_proj_comm
import Theorems.hex_60.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_exists_isKHWVec_of_isKTypeOf
import Theorems.hex_fd.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_exists_layer_of_mem_genSub
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_b7.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_kStable_of_isKStableSub
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hVf : FiniteDimensional ℂ V) (hVk : IsKStableSub ε E V) {μ : Fin n → ℝ} {S : Submodule ℂ H}
    (hS : S ≤ closGen E V) (hST : Formalism.MainNotions.S.IsKTypeOf ε σ μ S) :
    ∃ w : D, w ∈ genSub E V ∧ w ≠ 0 ∧ IsKHWVec ε E μ w := by
  classical
  have hE := hD.glRep
  obtain ⟨v, hvS, hv0, -⟩ := hST.2.2.2.1
  have hex : ∃ y : D, y ∈ genSub E V ∧ inner ℂ v (y : H) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 : (genSub E V).map D.subtype ≤ (ℂ ∙ v)ᗮ := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hno y hy
    have h2 : closGen E V ≤ (ℂ ∙ v)ᗮ :=
      Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal _)
    have h3 := h2 (hS hvS)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h3
    exact hv0 (inner_self_eq_zero.1 h3)
  obtain ⟨y, hyg, hyv⟩ := hex
  obtain ⟨m, hym⟩ := exists_layer_of_mem_genSub hE hVk hyg
  have hLf : FiniteDimensional ℂ (layer ε E V m) := finiteDimensional_layer hVf m
  have hLk := kStable_of_isKStableSub hσ hD (layer ε E V m) hLf (layer_kStable hE hVk m)
  set W : Submodule ℂ H := (layer ε E V m).map D.subtype with hWdef
  have : FiniteDimensional ℂ W := inferInstance
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hWK : ∀ k ∈ Kset ε, ∀ x ∈ W, σ k x ∈ W := by
    rintro k hk _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, e⟩ := hLk k hk u hu
    exact ⟨w, hw, e⟩
  have hWoK : ∀ k ∈ Kset ε, ∀ x ∈ Wᗮ, σ k x ∈ Wᗮ := by
    intro k hk
    obtain ⟨hk', hkk⟩ := UnitaryGroupOfForm.K_inv hk
    exact UnitaryGroupOfForm.orth_stable hσ (UnitaryGroupOfForm.K_mem_UJ hk) (UnitaryGroupOfForm.K_mem_UJ hk') hkk W (hWK _ hk')
  have hPc : ∀ k ∈ Formalism.REAL.Kset ε, ∀ x, W.starProjection.toLinearMap (σ k x) =
      σ k (W.starProjection.toLinearMap x) := fun k hk x =>
    UnitaryGroupOfForm.proj_comm W (σ k) (hWK k hk) (hWoK k hk) x
  have hyW : (y : H) ∈ W := ⟨y, hym, rfl⟩
  have hinj : ∀ x ∈ S, W.starProjection.toLinearMap x = 0 → x = 0 := by
    intro x hx hPx
    let T : Submodule ℂ H := S ⊓ LinearMap.ker W.starProjection.toLinearMap
    have hT : Formalism.MainNotions.S.IsKStableOn ε σ T := fun g hg z hz =>
      ⟨hST.2.1 g hg z hz.1, LinearMap.mem_ker.2 (by rw [hPc g hg, LinearMap.mem_ker.1 hz.2, map_zero])⟩
    rcases hST.2.2.1 T inf_le_left hT with h | h
    · have hxT : x ∈ T := ⟨hx, hPx⟩
      rw [h, Submodule.mem_bot] at hxT
      exact hxT
    · exfalso
      have hvT : v ∈ T := by rw [h]; exact hvS
      apply hyv
      have e1 : inner ℂ v (y : H) = inner ℂ (W.starProjection v) (y : H) := by
        rw [Submodule.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.2 hyW]
      rw [e1, show W.starProjection v = 0 from hvT.2, inner_zero_left]
  have hKT := kType_map_of_inj hST W.starProjection.toLinearMap hPc hinj
  have hSD : S.map W.starProjection.toLinearMap ≤ D := by
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨u, -, e⟩ := W.starProjection_apply_mem x
    show W.starProjection x ∈ D
    rw [← e]
    exact u.2
  obtain ⟨w, hwS, hw0, hwK⟩ := exists_isKHWVec_of_isKTypeOf hσ hD hKT hSD
  refine ⟨w, ?_, hw0, hwK⟩
  obtain ⟨x, -, e⟩ := hwS
  obtain ⟨u, hu, e'⟩ := W.starProjection_apply_mem x
  have huw : u = w := Subtype.ext (e'.trans e)
  exact layer_le_genSub m (huw ▸ hu)
end ReciprocityTheory.ChartRestriction.DS
