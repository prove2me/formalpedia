-- Prove2me | Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_Infinite
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:07.033502+00:00
-- url     : https://prove2.me/theorems/d3ac0718-9cc8-535d-996b-8f8c3037ed6b
-- title:
--   Infinite
-- statement:
--   Definitions and structural lemmas for Infinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_Global_IdeleNorm_nonempty_infinitePlacesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
section Conj
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
open scoped Classical in

def conjOfEmbedding (φ : L →+* ℂ) : L ≃ₐ[K] L :=
  if h : ∃ σ : L ≃ₐ[K] L, IsConj φ σ then h.choose else 1
theorem conjOfEmbedding_eq {φ : L →+* ℂ} {σ : L ≃ₐ[K] L} (hσ : IsConj φ σ) :
    conjOfEmbedding φ = σ := by
  have h : ∃ σ : L ≃ₐ[K] L, IsConj φ σ := ⟨σ, hσ⟩
  rw [conjOfEmbedding, dif_pos h]
  exact h.choose_spec.ext hσ
theorem conjOfEmbedding_of_not {φ : L →+* ℂ} (h : ¬ ∃ σ : L ≃ₐ[K] L, IsConj φ σ) :
    conjOfEmbedding (K := K) φ = 1 := by
  rw [conjOfEmbedding, dif_neg h]
theorem conjOfEmbedding_mul_self (φ : L →+* ℂ) :
    conjOfEmbedding (K := K) φ * conjOfEmbedding φ = 1 := by
  by_cases hφ : ∃ σ : L ≃ₐ[K] L, IsConj φ σ
  · obtain ⟨σ, hσ⟩ := hφ
    rw [conjOfEmbedding_eq hσ]
    exact AlgEquiv.ext fun x ↦ isConj_apply_apply hσ x
  · rw [conjOfEmbedding_of_not hφ, mul_one]
variable (K) in

def conjAt (w : InfinitePlace L) : L ≃ₐ[K] L :=
  conjOfEmbedding w.embedding
theorem conjAt_mul_self (w : InfinitePlace L) : conjAt K w * conjAt K w = 1 :=
  conjOfEmbedding_mul_self _
end Conj
section Completion
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] {v : InfinitePlace K}
  (w : InfinitePlace L) [w.LiesOver v]
end Completion
section Symbol
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : InfinitePlace K)
open scoped Classical in

def infiniteLocalSymbol : v.Completionˣ →* (L ≃ₐ[K] L) :=
  if hv : v.IsReal then
    (InfinitePlace.realSignHom (conjAt K ((IdeleNorm.nonempty_infinitePlacesOver L v).some :
        InfinitePlace L)) (conjAt_mul_self _)).comp
      (Units.map (extensionEmbeddingOfIsReal hv).toMonoidHom)
  else 1
end Symbol
end
end GroundTheory.Global


