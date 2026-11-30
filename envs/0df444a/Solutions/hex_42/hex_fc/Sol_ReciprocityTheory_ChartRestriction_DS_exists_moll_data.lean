-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_moll_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:37.45868+00:00
-- url     : https://prove2.me/submissions/7b1fd40c-7b07-4335-8349-fdcd3606be0e

import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Theorems.hex_0a.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_opConv_smooth
import Theorems.hex_85.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_exists_good_moll
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_opConv_comm_K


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
open scoped ContDiff Convolution
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_14
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] arbMS
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_64
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    ∃ α : Matrix (Fin n) (Fin n) ℂ → ℂ,
      (∀ v w : H, opConv ε σ α (v + w) = opConv ε σ α v + opConv ε σ α w) ∧
      (∀ (c : ℂ) (v : H), opConv ε σ α (c • v) = c • opConv ε σ α v) ∧
      (∀ k ∈ Kset ε, ∀ v : H, σ k (opConv ε σ α v) = opConv ε σ α (σ k v)) ∧
      (∀ v : H, IsSmoothVecU ε σ (opConv ε σ α v)) ∧
      ∀ w ∈ S, ‖opConv ε σ α w - w‖ ≤ ‖w‖ / 2 := by
  obtain ⟨α, hαs, hαc, hαK, hS⟩ := exists_good_moll hσ S
  exact ⟨α, fun v w => opConv_add hσ hαs.continuous hαc v w, fun c v => opConv_smul c v,
    fun k hk v => opConv_comm_K hσ hαs.continuous hαc hαK hk v,
    fun v => opConv_smooth hσ v hαs hαc, hS⟩
end ReciprocityTheory.ChartRestriction.DS
