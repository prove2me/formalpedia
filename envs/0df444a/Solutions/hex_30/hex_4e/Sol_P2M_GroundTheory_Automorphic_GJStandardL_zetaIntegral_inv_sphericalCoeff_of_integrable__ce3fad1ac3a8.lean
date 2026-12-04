-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GJStandardL_zetaIntegral_inv_sphericalCoeff_of_integrable__ce3fad1ac3a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:09:21.439558+00:00
-- url     : https://prove2.me/submissions/44e7f442-d925-49f9-b7d5-ad7573534032

import Mathlib
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Theorems.hex_74.hex_22.Thm_GroundTheory_Automorphic_GJStandardL_matrixCoeff_inv_eq_contragredient
import Theorems.hex_8f.hex_d1.Thm_GroundTheory_Automorphic_GJStandardL_exists_satakeParameter_contragredient
import Theorems.hex_00.hex_61.Thm_GroundTheory_Automorphic_GodementJacquet_zetaIntegral_sphericalCoeff_of_integrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution [NeZero n]
    (π : Representation ℂ (GL (Fin n) F) V) [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {v₀ : V} {ℓ₀ : Module.Dual ℂ V}
    (hℓ₀K : ℓ₀ ∈ fixedVectors (Representation.dual π) (integralGL F n)) (hℓ₀ : ℓ₀ v₀ = 1) {s : ℂ}
    (hI : Integrable (fun g : GL (Fin n) F ↦ integralIndicator F n (g : Matrix (Fin n) (Fin n) F) *
      Parabolic.matrixCoeff π v₀ ℓ₀ g⁻¹ * detPow g (s + ((n : ℂ) - 1) / 2)) μ) :
    ∃ z' : Fin n → ℂˣ, Spherical.IsSatakeParameter (contragredient π) μ z' ∧
      (∀ i, ‖(z' i : ℂ) * qs F s‖ < 1) ∧
      (∀ t : ℂ, LFunction (contragredient π) t = ∏ i, (1 - (z' i : ℂ) * qs F t)⁻¹) ∧
      zetaIntegral μ (integralIndicator F n) (fun g ↦ Parabolic.matrixCoeff π v₀ ℓ₀ g⁻¹) s =
        (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * LFunction (contragredient π) s := by
  have hsm : ℓ₀ ∈ smoothVectors (Representation.dual π) :=
    mem_smoothVectors_of_mem_fixedVectors (isOpen_integralGL F n) hℓ₀K
  obtain ⟨z', hz', hL⟩ := exists_satakeParameter_contragredient π hπ μ hℓ₀K hℓ₀
  have hfix : (⟨ℓ₀, hsm⟩ : smoothVectors (Representation.dual π)) ∈
      fixedVectors (contragredient π) (integralGL F n) :=
    mem_fixedVectors_contragredient.2 (mem_fixedVectors_dual.1 hℓ₀K)
  have hev : evalSmooth π v₀ ⟨ℓ₀, hsm⟩ = 1 := hℓ₀
  have hfun : (fun g : GL (Fin n) F ↦ Parabolic.matrixCoeff π v₀ ℓ₀ g⁻¹) =
      Parabolic.matrixCoeff (contragredient π) ⟨ℓ₀, hsm⟩ (evalSmooth π v₀) :=
    funext (matrixCoeff_inv_eq_contragredient π v₀ hsm)
  have hI' : Integrable (fun g : GL (Fin n) F ↦ integralIndicator F n (g : Matrix (Fin n) (Fin n) F) *
      Parabolic.matrixCoeff (contragredient π) ⟨ℓ₀, hsm⟩ (evalSmooth π v₀) g *
        detPow g (s + ((n : ℂ) - 1) / 2)) μ := hI
  obtain ⟨hw, heq⟩ := zetaIntegral_sphericalCoeff_of_integrable μ hz' hfix hev hI'
  refine ⟨z', hz', hw, hL, ?_⟩
  rw [hfun, heq, hL s]
end GroundTheory.Automorphic.GJStandardL
