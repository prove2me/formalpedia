-- Prove2me | solution 1 for GroundTheory.LocalField.sum_mul_artinCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:54:02.481659+00:00
-- url     : https://prove2.me/submissions/45576d82-5454-40eb-81bc-eead7ab03266

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Theorems.hex_5e.hex_cd.Thm_GroundTheory_LocalField_artinCharacter_eq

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
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.LocalField
theorem _root_.solution (χ : (L ≃ₐ[K] L) → ℂ) :
    ∑ σ : L ≃ₐ[K] L, χ σ * (artinCharacter K L σ : ℂ) =
      residueDegree K L * ∑ σ : L ≃ₐ[K] L, ((lowerIndex K L σ).toNat : ℂ) * (χ 1 - χ σ) := by
  classical
  have h : ∀ σ : L ≃ₐ[K] L, χ σ * (artinCharacter K L σ : ℂ) = residueDegree K L *
      ((if σ = 1 then χ 1 * ∑ τ : L ≃ₐ[K] L, ((lowerIndex K L τ).toNat : ℂ) else 0) -
        (lowerIndex K L σ).toNat * χ σ) := by
    intro σ
    rw [artinCharacter_eq]
    split_ifs with hσ
    · subst hσ
      ring
    · ring
  rw [Finset.sum_congr rfl fun σ _ ↦ h σ, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring
end GroundTheory.LocalField
