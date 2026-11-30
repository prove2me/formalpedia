-- Prove2me | solution 1 for GroundTheory.LocalField.charInner_swanCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:12:28.866434+00:00
-- url     : https://prove2.me/submissions/fe33c62e-a1d6-489f-b68b-426cd3476654

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {E : Subgroup (L ≃ₐ[K] L) → Prop}
omit [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (ψ : (L ≃ₐ[K] L) → ℂ) :
    charInner (L ≃ₐ[K] L) (fun σ ↦ (swanCharacter K L σ : ℂ)) ψ =
      charSwanConductor K L (fun σ ↦ ψ σ⁻¹) := by
  rw [charInner_apply, charSwanConductor]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ mul_comm _ _
end GroundTheory.LocalField
