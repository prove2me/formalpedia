-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_bil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:27:08.769499+00:00
-- url     : https://prove2.me/submissions/52353bf1-4e8c-48cb-abbb-6412766c092c

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (μ : V₁ →ₗ[Kf] V₂ →ₗ[Kf] V) {M₁ : Submodule O V₁} {M₂ : Submodule O V₂} {M : Submodule O V}
    (hμ : ∀ F ∈ M₁, ∀ z ∈ M₂, μ F z ∈ M) {a b : Kf} {F : V₁} {z : V₂} (hF : F ∈ scale a M₁)
    (hz : z ∈ scale b M₂) : μ F z ∈ scale (a * b) M := by
  obtain ⟨F₀, hF₀, rfl⟩ := hF
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  refine ⟨μ F₀ z₀, hμ F₀ hF₀ z₀ hz₀, ?_⟩
  show (a * b) • μ F₀ z₀ = μ (a • F₀) (b • z₀)
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]
end Formalism.MainNotions.flipOneThree.Pf
