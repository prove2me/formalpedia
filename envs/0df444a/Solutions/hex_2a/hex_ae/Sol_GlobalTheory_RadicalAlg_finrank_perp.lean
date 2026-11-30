-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.finrank_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:36:41.888094+00:00
-- url     : https://prove2.me/submissions/17b9f582-795f-4d28-bfeb-97d0b6d8e670

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_5f.hex_65.Thm_GlobalTheory_RadicalAlg_mem_perp
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.RadicalAlg
theorem _root_.solution (U : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ U + Module.finrank ℂ (perp ε U) = n := by
  let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  have hJ : Matrix.toLin' (Jm ε) ∘ₗ Matrix.toLin' (Jm ε) = LinearMap.id := by
    rw [← Matrix.toLin'_mul, Jm_mul_self, Matrix.toLin'_one]
  let eJ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofLinear _ _ hJ hJ
  have hm : (perp ε U).map ((eJ.trans e : _ ≃ₗ[ℂ] _) : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      (U.map (e : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))ᗮ := by
    ext z
    obtain ⟨y, rfl⟩ := (eJ.trans e).surjective z
    have hi : ∀ x, inner ℂ (e x) ((eJ.trans e) y) = star x ⬝ᵥ (Jm ε *ᵥ y) := fun x => by
      rw [dotProduct_comm]; rfl
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_orthogonal, mem_perp]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      exact (hi x).trans (h x hx)
    · intro h x hx
      exact (hi x).symm.trans (h _ ⟨x, hx, rfl⟩)
  have h := Submodule.finrank_add_finrank_orthogonal
    (U.map (e : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
  rw [← hm, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, finrank_euclideanSpace_fin] at h
  exact h
end GlobalTheory.RadicalAlg
