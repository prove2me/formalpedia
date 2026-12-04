-- Prove2me | solution 1 for GroundTheory.LocalField.addVal_discr_eq_sum_irrChars_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:37:30.554104+00:00
-- url     : https://prove2.me/submissions/78e6a4e2-1a62-4546-b485-8f922107988f

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_95.hex_ef.Thm_GroundTheory_LocalField_exists_nat_charArtinConductor
import Theorems.hex_62.hex_38.Thm_GroundTheory_LocalField_IsIrrCharacter_exists_one
import Theorems.hex_37.hex_be.Thm_GroundTheory_LocalField_IsIrrCharacter_isCharacter
import Theorems.hex_63.hex_5b.Thm_GroundTheory_LocalField_addVal_discr_eq_sum_irrChars
import Theorems.hex_f8.hex_d6.Thm_GroundTheory_LocalField_mem_irrChars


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
namespace GroundTheory.LocalField
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝒪[K] 𝒪[L]) :
    ∃ f d : ((L ≃ₐ[K] L) → ℂ) → ℕ, (∀ χ ∈ irrChars (L ≃ₐ[K] L),
      charArtinConductor K L χ = f χ ∧ χ 1 = d χ) ∧
      IsDiscreteValuationRing.addVal 𝒪[K] (Algebra.discr 𝒪[K] b) =
        ((∑ χ ∈ irrChars (L ≃ₐ[K] L), d χ * f χ : ℕ) : ℕ∞) := by
  have hf : ∀ χ ∈ irrChars (L ≃ₐ[K] L), ∃ n : ℕ, charArtinConductor K L χ = n := fun χ hχ ↦
    exists_nat_charArtinConductor (mem_irrChars.mp hχ).isCharacter
  have hd : ∀ χ ∈ irrChars (L ≃ₐ[K] L), ∃ n : ℕ, χ 1 = n := fun χ hχ ↦
    let ⟨n, _, hn⟩ := (mem_irrChars.mp hχ).exists_one
    ⟨n, hn⟩
  choose! f hf using hf
  choose! d hd using hd
  obtain ⟨n, hn, hsum⟩ := addVal_discr_eq_sum_irrChars (K := K) (L := L) b
  refine ⟨f, d, fun χ hχ ↦ ⟨hf χ hχ, hd χ hχ⟩, ?_⟩
  rw [hn]
  congr 1
  apply Nat.cast_injective (R := ℂ)
  rw [hsum]
  push_cast
  exact Finset.sum_congr rfl fun χ hχ ↦ by rw [hf χ hχ, hd χ hχ]
end GroundTheory.LocalField
