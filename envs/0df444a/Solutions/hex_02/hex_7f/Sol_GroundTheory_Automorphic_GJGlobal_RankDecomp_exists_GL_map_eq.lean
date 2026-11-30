-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.RankDecomp.exists_GL_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:54.383672+00:00
-- url     : https://prove2.me/submissions/51aa0126-8985-497a-8b4e-86f3395dd5b6

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Theorems.hex_9c.hex_e8.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_finrank_U0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}
namespace GroundTheory.Automorphic.GJGlobal.RankDecomp
theorem _root_.solution (hk : k ≤ n) {W : Submodule K (Fin n → K)} (hW : finrank K W = k) :
    ∃ δ : GL (Fin n) K, ∀ v, v ∈ W ↔ (δ : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k := by
  obtain ⟨C, hC⟩ := W.exists_isCompl
  obtain ⟨C', hC'⟩ := (U0 (K := K) (n := n) k).exists_isCompl
  have h1 : finrank K W = finrank K (U0 (K := K) (n := n) k) := by rw [hW, finrank_U0 hk]
  have h2 : finrank K C = finrank K C' := by
    have a := Submodule.finrank_add_eq_of_isCompl hC
    have b := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    (Submodule.prodEquivOfIsCompl W C hC).symm ≪≫ₗ
      ((LinearEquiv.ofFinrankEq W (U0 k) h1).prodCongr (LinearEquiv.ofFinrankEq C C' h2)) ≪≫ₗ
      Submodule.prodEquivOfIsCompl (U0 k) C' hC'
  have he : ∀ v, v ∈ W ↔ e v ∈ U0 k := by
    intro v
    obtain ⟨⟨w, c⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl W C hC).surjective v
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
    simp only [Submodule.coe_prodEquivOfIsCompl']
    constructor
    · intro hv
      have hc : (c : Fin n → K) = 0 := by
        have hcW : (c : Fin n → K) ∈ W := by
          have := W.sub_mem hv w.2
          simpa using this
        have := Submodule.disjoint_def.1 hC.disjoint _ hcW c.2
        exact this
      have hc0 : c = 0 := Subtype.ext hc
      subst hc0
      simp
    · intro hv
      have hc : ((LinearEquiv.ofFinrankEq C C' h2 c : C') : Fin n → K) = 0 := by
        have hcU : ((LinearEquiv.ofFinrankEq C C' h2 c : C') : Fin n → K) ∈ U0 k := by
          have hw := (LinearEquiv.ofFinrankEq W (U0 (K := K) (n := n) k) h1 w).2
          have := Submodule.sub_mem (U0 (K := K) (n := n) k) hv hw
          rwa [add_sub_cancel_left] at this
        exact Submodule.disjoint_def.1 hC'.disjoint _ hcU (LinearEquiv.ofFinrankEq C C' h2 c).2
      have hc0 : c = 0 := by
        have : (LinearEquiv.ofFinrankEq C C' h2 c) = 0 := Subtype.ext hc
        exact (LinearEquiv.ofFinrankEq C C' h2).map_eq_zero_iff.1 this
      subst hc0
      simp
  let A := LinearMap.toMatrix' (e : (Fin n → K) →ₗ[K] (Fin n → K))
  let B := LinearMap.toMatrix' (e.symm : (Fin n → K) →ₗ[K] (Fin n → K))
  have hAB : A * B = 1 := by
    simp only [A, B, ← LinearMap.toMatrix'_comp]
    rw [show ((e : (Fin n → K) →ₗ[K] (Fin n → K)).comp (e.symm : (Fin n → K) →ₗ[K] (Fin n → K))) =
      LinearMap.id from by ext; simp]
    exact LinearMap.toMatrix'_id
  have hBA : B * A = 1 := by
    simp only [A, B, ← LinearMap.toMatrix'_comp]
    rw [show ((e.symm : (Fin n → K) →ₗ[K] (Fin n → K)).comp (e : (Fin n → K) →ₗ[K] (Fin n → K))) =
      LinearMap.id from by ext; simp]
    exact LinearMap.toMatrix'_id
  refine ⟨⟨A, B, hAB, hBA⟩, fun v => ?_⟩
  show v ∈ W ↔ A.mulVec v ∈ U0 k
  rw [LinearMap.toMatrix'_mulVec]
  exact he v
end GroundTheory.Automorphic.GJGlobal.RankDecomp
