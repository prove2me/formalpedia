-- Prove2me | Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:24.005818+00:00
-- url     : https://prove2.me/theorems/be97d696-3306-5ebe-8700-5c9c8fe9d3d0
-- title:
--   Schwartz Integral Eq Of Bounds
-- statement:
--   Definitions and structural lemmas for Schwartz Integral Eq Of Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfBounds.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
noncomputable def weightedDeriv (m n : ℕ) (φ : SchwartzMap D ℂ) :
    D →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (‖x‖ ^ m) • iteratedFDeriv ℝ n φ x)
    ((continuous_norm.pow m).smul ((φ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)))
    (SchwartzMap.seminorm ℂ m n φ)
    (fun x => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact SchwartzMap.le_seminorm ℂ m n φ x)
lemma weightedDeriv_apply (m n : ℕ) (φ : SchwartzMap D ℂ) (x : D) :
    weightedDeriv m n φ x = (‖x‖ ^ m) • iteratedFDeriv ℝ n φ x := rfl
lemma norm_weightedDeriv_le (m n : ℕ) (φ : SchwartzMap D ℂ) :
    ‖weightedDeriv m n φ‖ ≤ SchwartzMap.seminorm ℂ m n φ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (apply_nonneg _ _) _
abbrev Target (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (N : ℕ) :=
  (m : Fin (N + 1)) → (n : Fin (N + 1)) →
    (D →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin (n : ℕ) => D) ℂ)
noncomputable def embLin (N : ℕ) : SchwartzMap D ℂ →ₗ[ℂ] Target D N where
  toFun φ m n := weightedDeriv m n φ
  map_add' φ ψ := by
    funext m n; ext x : 1
    have e : (⇑(φ + ψ) : D → ℂ) = ⇑φ + ⇑ψ := rfl
    simp only [Pi.add_apply, BoundedContinuousFunction.coe_add, weightedDeriv_apply, e]
    rw [iteratedFDeriv_add_apply ((φ.smooth ⊤).of_le (mod_cast le_top)).contDiffAt
      ((ψ.smooth ⊤).of_le (mod_cast le_top)).contDiffAt, smul_add]
  map_smul' a φ := by
    funext m n; ext x : 1
    have e : (⇑(a • φ) : D → ℂ) = a • ⇑φ := rfl
    simp only [Pi.smul_apply, BoundedContinuousFunction.coe_smul, weightedDeriv_apply, e,
      RingHom.id_apply]
    rw [iteratedFDeriv_const_smul_apply ((φ.smooth ⊤).of_le (mod_cast le_top)).contDiffAt,
      smul_comm]
noncomputable def emb (N : ℕ) : SchwartzMap D ℂ →L[ℂ] Target D N :=
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ) (embLin N) (map_add _) (map_smul _)
    ⟨Finset.range (N + 1) ×ˢ Finset.range (N + 1), 1, zero_le_one, fun φ => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).2 fun m => ?_
      refine (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).2 fun n => ?_
      refine (norm_weightedDeriv_le m n φ).trans ?_
      exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ D ℂ) (i := ((m : ℕ), (n : ℕ)))
        (Finset.mem_product.2 ⟨Finset.mem_range.2 m.2, Finset.mem_range.2 n.2⟩)⟩
end GlobalTheory.SchwartzFormIntegral


