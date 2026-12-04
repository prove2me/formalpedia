-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_bound_tsum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:32:18.170251+00:00
-- url     : https://prove2.me/submissions/5c815643-c90a-4970-b607-b2d3a1949e54

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_c8.hex_91.Thm_GroundTheory_Automorphic_GJGlobal_exists_tsum_norm_le_siegel
import Theorems.hex_3b.hex_a4.Thm_GroundTheory_Automorphic_GJGlobal_summable_tsum_reindex
import Theorems.hex_50.hex_cd.Thm_GroundTheory_Automorphic_GJGlobal_exists_norm_le_of_mem_siegelSet
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_b9.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_centralSection_mul_mem_normOneGL
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {ψ : AdelicGLn.AdelicGL K n → ℂ}
    (hψ : ψ ∈ AutomorphicForm.cuspForms K n) (y : AdelicGLn.AdelicGL K n) :
    ∃ C : ℝ, ∀ g ∈ Reduction.normOneGL K n,
      Summable (fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat ξ * (g : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
      ‖ψ g‖ * ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) *
        ratMat ξ * (g : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤ C := by
  obtain ⟨ω, hω, hωB, t₀, ht₀, hsieg⟩ := Reduction.exists_siegelSet (K := K) n
  set M : ℕ := Module.finrank ℝ (Fin n × Fin n → mixedEmbedding.mixedSpace K) + 1 with hM
  obtain ⟨C, hC, hbound⟩ := exists_tsum_norm_le_siegel hΦ hω t₀ (M := M) (by omega)
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_mem_siegelSet hψ hω hωB ht₀ M
  obtain ⟨s, y₁, -, rfl⟩ := CuspidalSpectrum.exists_centralSection_mul_mem_normOneGL y
  obtain ⟨γ₁, hγ₁⟩ := hsieg y₁⁻¹
  set x' := AdelicGLn.diagonal K n γ₁ * y₁⁻¹
  set m := (max 1 (centralScale (K := K) n s)⁻¹) ^ M
  have hm0 : 0 ≤ m := pow_nonneg (zero_le_one.trans (le_max_left _ _)) M
  refine ⟨max C₁ 0 * C * m * AutomorphicForm.height x' ^ M, fun g hg => ?_⟩
  obtain ⟨γ₂, hγ₂⟩ := hsieg g
  have hγ₂1 : AdelicGLn.diagonal K n γ₂ * g ∈ Reduction.normOneGL K n :=
    mul_mem (Reduction.rationalGL_le_normOneGL ⟨γ₂, rfl⟩) hg
  have hy : Reduction.centralSection K n s * y₁ = Reduction.centralSection K n s * (y₁⁻¹)⁻¹ := by
    rw [inv_inv]
  rw [hy]
  obtain ⟨hsum, hle⟩ := hbound _ hγ₁ _ hγ₂ s
  obtain ⟨hiff, heq⟩ := summable_tsum_reindex Φ s y₁⁻¹ g γ₁ γ₂
  refine ⟨hiff.1 hsum, ?_⟩
  rw [← heq, ← hψ.1.isLeftInvariant γ₂ g]
  set g' := AdelicGLn.diagonal K n γ₂ * g
  have hg' := hC₁ g' hγ₂ hγ₂1
  have hhg := AutomorphicForm.height_pos g'
  have hhx := AutomorphicForm.height_pos x'
  have hpg : ‖ψ g'‖ ≤ max C₁ 0 * (AutomorphicForm.height g' ^ M)⁻¹ :=
    hg'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (pow_nonneg hhg.le _)))
  calc ‖ψ g'‖ * ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ (((Reduction.centralSection K n s * x'⁻¹ :
        AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
          (g' : Matrix (Fin n) (Fin n) 𝔸[K]))‖
      ≤ (max C₁ 0 * (AutomorphicForm.height g' ^ M)⁻¹) *
          (C * m * (AutomorphicForm.height x' * AutomorphicForm.height g') ^ M) :=
        mul_le_mul hpg hle (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
    _ = max C₁ 0 * C * m * AutomorphicForm.height x' ^ M := by
        rw [mul_pow]
        field_simp
end GroundTheory.Automorphic.GJGlobal
