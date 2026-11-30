-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_III
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:24:03.446223+00:00
-- url     : https://prove2.me/submissions/2cc5e6c2-f6a9-419c-a43b-2609b0d92bfb

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Theorems.hex_23.hex_4a.Thm_GroundTheory_Arith_Abelian_knBound_two
import Theorems.hex_58.hex_9d.Thm_GroundTheory_Arith_Abelian_triple_cusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄)
    (h6 : π ∣ W.a₆) (h4' : ¬π ^ 2 ∣ W.a₄) : KNBound K W 2 := by
  refine knBound_two K W fun P Q R hP hQ hR hs => ?_
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, -, -, -, -, -, -, ⟨X₁, rfl⟩, -, ⟨X₂, rfl⟩, -, ⟨X₃, rfl⟩, -,
    ⟨L, rfl⟩, ⟨V, rfl⟩, -, -, -, -, v2, -⟩ := triple_cusp K W hπ h1 h2 h3 h4 h6 hP hQ hR hs
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₃, hA₃⟩ := h3
  apply h4'
  refine ⟨X₁ * X₂ + X₁ * X₃ + X₂ * X₃ + 2 * L * V + A₁ * V + A₃ * L, ?_⟩
  rw [hA₁, hA₃] at v2
  linear_combination -v2
end GroundTheory.Arith.Abelian
