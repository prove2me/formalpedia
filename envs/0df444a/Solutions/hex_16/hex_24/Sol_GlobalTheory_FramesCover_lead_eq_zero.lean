-- Prove2me | solution 1 for GlobalTheory.FramesCover.lead_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:14:03.836634+00:00
-- url     : https://prove2.me/submissions/a6f55bf9-6a7c-43ed-9975-f5b5bf37901d

import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_a0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodCoordinatesQuadraticRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open Set Filter Topology
namespace GlobalTheory
namespace FramesCover
theorem _root_.solution {α β γ δ α' β' γ' δ' t₁ t₂ : ℂ} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₁₂ : t₁ ≠ t₂)
    (e₀ : α * β = γ * δ) (e₁ : (α + t₁ * α') * (β + t₁ * β') = (γ + t₁ * γ') * (δ + t₁ * δ'))
    (e₂ : (α + t₂ * α') * (β + t₂ * β') = (γ + t₂ * γ') * (δ + t₂ * δ')) : α' * β' = γ' * δ' := by
  have h : (α' * β' - γ' * δ') * (t₁ * t₂ * (t₂ - t₁)) = 0 := by
    linear_combination t₁ * e₂ - t₂ * e₁ + (t₂ - t₁) * e₀
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h (mul_ne_zero (mul_ne_zero h₁ h₂) (sub_ne_zero.mpr h₁₂.symm))
end FramesCover
end GlobalTheory
