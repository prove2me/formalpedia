-- Prove2me | solution 1 for GlobalTheory.CommRepBlocks.coeff_mem_of_scalar_add_nilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:36.092219+00:00
-- url     : https://prove2.me/submissions/86ab320d-adf8-44f8-b8c1-477c4c80b216

import Mathlib
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommRepBlocks
open Module Matrix
variable {G : Type} [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ))
namespace GlobalTheory.CommRepBlocks
theorem _root_.solution (hS : BlockHyp H S) {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (T : G →* Module.End ℂ V) (χ : G → ℂ)
    (hnil : ∀ s, IsNilpotent (T s - algebraMap ℂ (Module.End ℂ V) (χ s)))
    (hH : ∀ γ ∈ H, T γ = 1)
    (hc : ∀ (φ : Module.Dual ℂ V) v, Continuous fun s => φ (T s v))
    (φ : Module.Dual ℂ V) (v : V) : (fun s => φ (T s v)) ∈ S := by
  let b := Module.finBasis ℂ V
  let e := LinearMap.toMatrixAlgEquiv b
  let ρ : G →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    (e.toRingEquiv.toMonoidHom).comp T
  have hρ : ∀ s, ρ s = LinearMap.toMatrix b b (T s) := fun s => by
    ext i j
    simp [ρ, e, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  have hmem : ∀ i j, (fun s => ρ s i j) ∈ S := by
    apply hS _ ρ χ
    · intro s
      have h := (hnil s).map e
      rw [map_sub, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one] at h
      exact h
    · intro γ hγ
      simp [ρ, hH γ hγ]
    · intro i j
      have : (fun s => ρ s i j) = fun s => b.coord i (T s (b j)) := by
        funext s; rw [hρ, LinearMap.toMatrix_apply]; rfl
      rw [this]; exact hc _ _
  have key : (fun s => φ (T s v)) = ∑ i, ∑ j, (φ (b i) * b.repr v j) • (fun s => ρ s i j) := by
    funext s
    have h1 : ∀ i, b.repr (T s v) i = ∑ j, ρ s i j * b.repr v j := fun i => by
      rw [← LinearMap.toMatrix_mulVec_repr b b (T s) v, hρ]; rfl
    calc φ (T s v) = ∑ i, b.repr (T s v) i * φ (b i) := by
          have h2 := congrArg φ (b.sum_repr (T s v))
          rw [map_sum] at h2
          simp only [map_smul, smul_eq_mul] at h2
          exact h2.symm
      _ = _ := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem i j)
end GlobalTheory.CommRepBlocks
