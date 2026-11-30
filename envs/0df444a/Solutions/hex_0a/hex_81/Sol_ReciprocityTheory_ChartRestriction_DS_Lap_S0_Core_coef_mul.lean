-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.coef_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:02.255704+00:00
-- url     : https://prove2.me/submissions/fab95d34-ffe7-426a-b59a-7c152bb34f8a

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_99.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntegralNormSqCoef
import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Theorems.hex_b1.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_mul_inv_UH
import Theorems.hex_e8.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_inv_mem_UH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
theorem _root_.solution (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H) (hσ : Formalism.MainNotions.S.IsURepOn (UH (Hpk k r)) σ)
    (y g : Mat k r) (hy : y ∈ UH (Hpk k r)) (hg : g ∈ UH (Hpk k r)) :
    ⟪w, σ (y * g) w⟫_ℂ = ⟪σ y⁻¹ w, σ g w⟫_ℂ := by
  have hyi := inv_mem_UH k r y hy
  have hmul := hσ.1.2
  have h1 : σ y (σ y⁻¹ w) = w := by
    rw [← ContinuousLinearMap.comp_apply, ← hmul y hy y⁻¹ hyi, mul_inv_UH k r hy, hσ.1.1]
    rfl
  let L : H →ₗᵢ[ℂ] H := ⟨(σ y).toLinearMap, hσ.2.1 y hy⟩
  have hL := L.inner_map_map (σ y⁻¹ w) (σ g w)
  rw [hmul y hy g hg, ContinuousLinearMap.comp_apply]
  have e : ⟪w, σ y (σ g w)⟫_ℂ = ⟪σ y (σ y⁻¹ w), σ y (σ g w)⟫_ℂ := by rw [h1]
  rw [e]
  exact hL
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
