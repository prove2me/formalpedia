-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.exists_apply_eq_sl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:46.026381+00:00
-- url     : https://prove2.me/submissions/eff82fb6-a8e5-4f0e-bad6-f667e93dc56b

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_6e.hex_66.Thm_GlobalTheory_KZ_ES_RootGal_lev_sl
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_KZ_ES_RootGal_exists_orbit_poly
import Theorems.hex_7f.hex_2f.Thm_GlobalTheory_KZ_ES_RootGal_exists_primitive
import Theorems.hex_99.hex_b8.Thm_GlobalTheory_KZ_ES_RootGal_apply_eq_sl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) (M₀ M m : ℕ) (hM : 0 < M) (hd : M₀ ∣ M) (U : X.K)
    (τ : rootF X M₀ M m U ≃ₐ[levF X M₀] rootF X M₀ M m U) :
    ∃ γ ∈ CongruenceSubgroup.Gamma M₀, ∀ (j : ℕ) (f : X.K) (hf : Lev X M f),
      ((τ ^ j) ⟨_, algebraMap_mem_rootF X M₀ M m U hf⟩ : AlgebraicClosure X.K) =
        algebraMap X.K (AlgebraicClosure X.K) (X.sl (ofSL (γ ^ j)) f) := by
  obtain ⟨B, hB⟩ := exists_orbit_poly X M₀ M hM
  obtain ⟨f₀, hf₀, hgen⟩ := exists_primitive X M₀ M hM hd
  obtain ⟨Q₁, hQ₁, -, hr₁⟩ := hB 1 one_pos f₀ hf₀
  have h₀ := algebraMap_mem_rootF X M₀ M m U hf₀
  have h1 : Polynomial.aeval (⟨_, h₀⟩ : rootF X M₀ M m U) Q₁ = 0 := by
    apply (algebraMap (rootF X M₀ M m U) (AlgebraicClosure X.K)).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact (hr₁ _).2 ⟨1, Subgroup.one_mem _, by rw [pow_one, map_one, X.sl_one]; rfl⟩
  have h2 : Polynomial.aeval (τ ⟨_, h₀⟩ : AlgebraicClosure X.K) Q₁ = 0 := by
    have h3 : Polynomial.aeval (τ ⟨_, h₀⟩) Q₁ = 0 := by
      rw [Polynomial.aeval_algHom_apply, h1, map_zero]
    have h4 := congrArg (algebraMap (rootF X M₀ M m U) (AlgebraicClosure X.K)) h3
    rwa [← Polynomial.aeval_algebraMap_apply, map_zero] at h4
  obtain ⟨γ, hγ, h⟩ := (hr₁ _).1 h2
  rw [pow_one] at h
  have hone : ∀ (f : X.K) (hf : Lev X M f),
      τ ⟨_, algebraMap_mem_rootF X M₀ M m U hf⟩ = ⟨_, algebraMap_mem_rootF X M₀ M m U (lev_sl X hf γ)⟩ := by
    intro f hf
    obtain ⟨g, _, hg, h5⟩ := apply_eq_sl X M₀ _ τ f₀ h₀ γ hγ h _ (hgen f hf)
    obtain rfl := (algebraMap X.K (AlgebraicClosure X.K)).injective hg
    exact Subtype.ext h5
  refine ⟨γ, hγ, fun j => ?_⟩
  induction j with
  | zero => intro f hf; rw [pow_zero, pow_zero, map_one, X.sl_one]; rfl
  | succ j ih =>
    intro f hf
    rw [pow_succ, AlgEquiv.mul_apply, hone f hf, ih _ (lev_sl X hf γ), pow_succ', map_mul, X.sl_mul]
end GlobalTheory.KZ.ES.RootGal
