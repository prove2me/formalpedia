-- Prove2me | solution 1 for GlobalTheory.TensorIrr.exists_op
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:27.779332+00:00
-- url     : https://prove2.me/submissions/9de31a15-860e-47b2-a134-8a04a992f313

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_89.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientSpaceStableEqBotOrTop
import Theorems.hex_d9.hex_20.Thm_Formalism_L2_DIV_actTen
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_ff.hex_34.Thm_Formalism_L2_DIV_rhoK_coe
import Theorems.hex_eb.hex_46.Thm_GlobalTheory_TensorIrr_bSq_coe
import Theorems.hex_36.hex_c6.Thm_GlobalTheory_TensorIrr_sqAct_one_of_mem
import Theorems.hex_64.hex_01.Thm_GlobalTheory_TensorIrr_ssB_mem
import Theorems.hex_39.hex_32.Thm_GlobalTheory_TensorIrr_tenAt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorIrr
open Formalism.L2.DIV
variable {K : Type} [Field K] {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (lam : ι → DomWeight n) (τ₀ : ι) (φ : nablaSq K n (lam τ₀) →ₗ[K] nablaSq K n (lam τ₀))
    (hφ : ∃ (s : Finset (GL (Fin n) K)) (c : GL (Fin n) K → K), ∀ f : nablaSq K n (lam τ₀),
      (φ f : MvPolynomial (Fin n × Fin n) K) = ∑ g ∈ s, c g • sqAct K n (lam τ₀) g f)
    (W : Submodule K (VV K lam)) (hW : ∀ g : ι → GL (Fin n) K, ∀ w ∈ W, rhoK lam g w ∈ W) :
    ∃ T : VV K lam →ₗ[K] VV K lam, (∀ w ∈ W, T w ∈ W) ∧ ∀ k : VVIdx lam,
      ((T (bVV K lam k) : VV K lam) : Pol K ι n) =
        ten (Function.update (fun τ => ssB K (lam τ).natW (k τ)) τ₀
          (φ (bSq (lam τ₀) (k τ₀)) : MvPolynomial (Fin n × Fin n) K)) := by
  obtain ⟨s, c, hc⟩ := hφ
  refine ⟨∑ g ∈ s, c g • rhoK lam (Function.update 1 τ₀ g), ?_, ?_⟩
  · intro w hw
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun g _ => by
      rw [LinearMap.smul_apply]
      exact W.smul_mem _ (hW _ _ hw)
  · intro k
    rw [hc, bSq_coe, ← tenAt_apply, map_sum, LinearMap.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply, Submodule.coe_smul, map_smul]
    congr 1
    rw [rhoK_coe, bVV_coe, bVVfun, actTen K ι n lam _ _, tenAt_apply]
    congr 1
    funext τ
    by_cases h : τ = τ₀
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne h, Pi.one_apply, sqAct_one_of_mem _ (ssB_mem _ _)]
