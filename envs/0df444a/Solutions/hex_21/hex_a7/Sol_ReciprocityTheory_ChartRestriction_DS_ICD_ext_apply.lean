-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.ext_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:25:07.099672+00:00
-- url     : https://prove2.me/submissions/0b0c4875-9653-487a-acd5-61922d271b47

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA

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
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {C₁ : Submodule ℂ H₁} [C₁.HasOrthogonalProjection] {C₂ : Submodule ℂ H₂}
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution (U : C₁ ≃ₗᵢ[ℂ] C₂) (v : H₁) (hv : v ∈ C₁) : ext U v = ((U ⟨v, hv⟩ : C₂) : H₂) := by
  show ((U (C₁.orthogonalProjectionOnto v) : C₂) : H₂) = _
  exact congrArg (fun z : C₁ => ((U z : C₂) : H₂))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := C₁) ⟨v, hv⟩)
end ReciprocityTheory.ChartRestriction.DS.ICD
