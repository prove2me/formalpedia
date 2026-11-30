-- Prove2me | solution 1 for GlobalTheory.T.K_finite_vectors_finite_matrix_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:13.838885+00:00
-- url     : https://prove2.me/submissions/49e44d16-3040-4cd0-93c6-97de493ab7fe

import Mathlib
import Definitions.hex_c9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteVectorsFiniteMatrixCoeff
import Mathlib
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteVectorsFiniteMatrixCoeffStatement
import Theorems.hex_28.hex_5a.Thm_GlobalTheory_LocFinIso_isoProj_locFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V), (1 : G) ∈ K → (∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) → (∀ k ∈ K, k⁻¹ ∈ K) → (∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D) → (∀ x ∈ D, ∃ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), LinearIndependent ℂ b ∧ (∀ i, b i ∈ D) ∧ x ∈ Submodule.span ℂ (Set.range b) ∧ (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) ∧ (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧ ContinuousOn A K) → ∀ Φ : ↥D, ∃ (m : ℕ) (τ : G → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))), (τ 1 = 1 ∧ (∀ k ∈ K, ∀ k' ∈ K, τ (k * k') = τ k * τ k') ∧ (∀ k ∈ K, ∀ v, ‖τ k v‖ = ‖v‖) ∧ ∀ v, ContinuousOn (fun k => τ k v) K) ∧ ∃ P : ↥D →ₗ[ℂ] ↥D, P Φ = Φ ∧ (∀ x, P (P x) = P x) ∧ (∀ x y : ↥D, ∃ (n : ℕ) (c : Fin n → ℂ) (k : Fin n → G), (∀ i, k i ∈ K) ∧ ((P x : ↥D) : V) = ∑ i, c i • ρ (k i) (x : V) ∧ ((P y : ↥D) : V) = ∑ i, c i • ρ (k i) (y : V) ∧ ((P y : ↥D) : V) = ∑ i, starRingEnd ℂ (c i) • ρ (k i)⁻¹ (y : V)) ∧ ∀ x : ↥D, ∃ T : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] V, (∀ k ∈ K, ∀ v, T (τ k v) = ρ k (T v)) ∧ ((P x : ↥D) : V) ∈ LinearMap.range T := by
  first | exact @GlobalTheory.LocFinIso.isoProj_locFin | exact GlobalTheory.LocFinIso.isoProj_locFin | (intros; apply GlobalTheory.LocFinIso.isoProj_locFin <;> assumption)
end _root_.GlobalTheory.T
