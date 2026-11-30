-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.GraphTrick.proj_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:58.356958+00:00
-- url     : https://prove2.me/submissions/852d655d-ac91-41b8-ab37-251c261ca970

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
import Theorems.hex_fa.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_act_inner
import Theorems.hex_28.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_act_act_inv
import Theorems.hex_8e.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_act_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ρ : G → (H →L[ℂ] H)} (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)
namespace ReciprocityTheory.ChartRestriction.DS.GraphTrick
theorem _root_.solution (hone : ρ 1 = 1) (hmul : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (w₀ : H) [(graph μ ρ w₀).HasOrthogonalProjection] (h : G) (y : WithLp 2 (H × Lp ℂ 2 μ)) :
    (graph μ ρ w₀).starProjection (act ρ hR h y) = act ρ hR h ((graph μ ρ w₀).starProjection y) := by
  have hmemP : ∀ z, (graph μ ρ w₀).starProjection z ∈ graph μ ρ w₀ := by
    intro z
    first
    | exact Submodule.starProjection_apply_mem _ z
    | (rw [Submodule.starProjection_apply]; exact ((graph μ ρ w₀).orthogonalProjection z).2)
  have horth : ∀ z, z - (graph μ ρ w₀).starProjection z ∈ (graph μ ρ w₀)ᗮ := by
    intro z
    first
    | exact Submodule.sub_starProjection_mem_orthogonal z
    | exact (graph μ ρ w₀).sub_starProjection_mem_orthogonal z
    | (rw [Submodule.starProjection_apply]; exact Submodule.sub_orthogonalProjection_mem_orthogonal z)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (act_mem hR hmul w₀ h (hmemP y))
  intro z hz
  rw [← act_act_inv hR hone hmul h z, inner_sub_left, act_inner hR hiso, act_inner hR hiso,
    ← inner_sub_left]
  exact Submodule.inner_left_of_mem_orthogonal (act_mem hR hmul w₀ h⁻¹ hz) (horth y)
end ReciprocityTheory.ChartRestriction.DS.GraphTrick
