-- Prove2me | solution 1 for GlobalTheory.TameTwist.sum_mul_eq_of_concentrated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:16.062545+00:00
-- url     : https://prove2.me/submissions/e85c3636-f979-4cd2-ac01-22b4d9863890

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_ca.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLocalEpsilonFactorMulTameChar
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.TameTwist
namespace GlobalTheory.TameTwist
theorem _root_.solution {U : Type} [CommGroup U] [Fintype U] (H : Subgroup U) (f g : U → ℂ)
    (hg : ∀ u, ∀ h ∈ H, g (u * h) = g u)
    (huniq : ∀ u v : U, (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (u * k * h) = μ * f (u * k)) →
      (¬ ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (v * k * h) = μ * f (v * k)) → u * v⁻¹ ∈ H) :
    ∃ u₀ : U, ∑ u, f u * g u = g u₀ * ∑ u, f u := by
  classical
  let Bad : U → Prop := fun u => ∃ h ∈ H, ∃ μ : ℂ, μ ≠ 1 ∧ ∀ k ∈ H, f (u * k * h) = μ * f (u * k)
  have hzero : ∀ u, Bad u → ∑ k : H, f (u * k) = 0 := by
    rintro u ⟨h, hh, μ, hμ, hf⟩
    have e : ∑ k : H, f (u * k) = μ * ∑ k : H, f (u * k) := by
      rw [Finset.mul_sum]
      calc ∑ k : H, f (u * k) = ∑ k : H, f (u * ((k * ⟨h, hh⟩ : H) : U)) :=
            (Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : H)) _ _ (fun k => rfl)).symm
        _ = ∑ k : H, μ * f (u * k) := Finset.sum_congr rfl fun k _ => by
            rw [Subgroup.coe_mul, ← mul_assoc]
            exact hf k k.2
    have h2 : (1 - μ) * ∑ k : H, f (u * k) = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hμ))
  have main : ∀ u₀ : U, (∀ u, ¬ Bad u → g u = g u₀) → ∑ u, f u * g u = g u₀ * ∑ u, f u := by
    intro u₀ hu₀
    have key : ∀ u, ∑ k : H, f (u * k) * (g (u * k) - g u₀) = 0 := by
      intro u
      have hgk : ∀ k : H, g (u * k) = g u := fun k => hg u k k.2
      simp_rw [hgk, ← Finset.sum_mul]
      by_cases hu : Bad u
      · rw [hzero u hu, zero_mul]
      · rw [hu₀ u hu, sub_self, mul_zero]
    have e : ∀ k : H, ∑ u, f (u * k) * (g (u * k) - g u₀) = ∑ u, f u * (g u - g u₀) := fun k =>
      Fintype.sum_equiv (Equiv.mulRight (k : U)) _ _ (fun u => rfl)
    have h2 : (Fintype.card H : ℂ) * ∑ u, f u * (g u - g u₀) = 0 := by
      calc (Fintype.card H : ℂ) * ∑ u, f u * (g u - g u₀) = ∑ k : H, ∑ u, f u * (g u - g u₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ k : H, ∑ u, f (u * k) * (g (u * k) - g u₀) := by simp_rw [e]
        _ = ∑ u, ∑ k : H, f (u * k) * (g (u * k) - g u₀) := Finset.sum_comm
        _ = 0 := by simp_rw [key, Finset.sum_const_zero]
    have h3 : ∑ u, f u * (g u - g u₀) = 0 :=
      (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h4 : ∑ u, f u * g u - g u₀ * ∑ u, f u = ∑ u, f u * (g u - g u₀) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [← sub_eq_zero, h4, h3]
  by_cases hex : ∃ u₀, ¬ Bad u₀
  · obtain ⟨u₀, hu₀⟩ := hex
    refine ⟨u₀, main u₀ fun u hu => ?_⟩
    have h1 : u₀ * (u₀⁻¹ * u) = u := mul_inv_cancel_left u₀ u
    have h2 : u₀⁻¹ * u ∈ H := by
      have := huniq u u₀ hu hu₀
      rwa [mul_comm] at this
    rw [← hg u₀ _ h2, h1]
  · push_neg at hex
    exact ⟨1, main 1 fun u hu => absurd (hex u) hu⟩
end GlobalTheory.TameTwist
