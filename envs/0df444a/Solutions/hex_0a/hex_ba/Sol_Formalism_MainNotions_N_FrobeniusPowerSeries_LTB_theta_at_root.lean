-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.theta_at_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:45.977603+00:00
-- url     : https://prove2.me/submissions/31e4352e-511e-4137-bb6c-6fb864bcb072

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt
import Theorems.hex_7d.hex_45.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_root_eq
import Theorems.hex_6d.hex_40.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_mem_max
import Theorems.hex_e7.hex_9a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_decomp
import Theorems.hex_15.hex_14.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_uniq
import Theorems.hex_17.hex_c6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_Fs_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
section Roots
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
end Roots
section Main
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
private theorem algHom_C_eq_C (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (a : O) : h (C a) = C a := by
  first
  | (rw [show (C a : O⟦X⟧) = a • (1 : O⟦X⟧) by rw [PowerSeries.smul_eq_C_mul, mul_one], map_smul,
      map_one])
  | (have e := h.commutes a; simpa using e)
private theorem coeff_one_one_add_X_pow_eq (n : ℕ) : coeff 1 ((1 + X : O⟦X⟧) ^ n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : coeff 1 ((1 + X : O⟦X⟧) ^ n * X) = 1 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_mul_X]
      simp
    rw [pow_succ, mul_add, mul_one, map_add, ih, e]
    push_cast
    ring
end Main
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime] (hl : ((l : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (φ₀ γ : O⟦X⟧ →ₐ[O] O⟦X⟧) (hφ₀ : φ₀ X = (1 + X) ^ l - 1) (hc : ∀ f, φ₀ (γ f) = γ (φ₀ f))
    (χ : O) (h0 : constantCoeff (γ X) = 0) (h1 : coeff 1 (γ X) = χ)
    (hχ : χ - 1 ∈ Ideal.span {((l : ℕ) : O)})
    (x₀ : O) (hx₀ : x₀ ≠ 0) (hroot : (1 + x₀) ^ l = 1)
    (Q : O⟦X⟧) (hQ : X * Q = (1 + X) ^ l - 1) (u : O⟦X⟧) (hu : IsUnit u) (θ : O⟦X⟧)
    (hθ : γ (u * Q) = u * Q * θ) :
    θ - C χ ∈ Ideal.span {X - C x₀} := by
  set I : Ideal O⟦X⟧ := Ideal.span {X - C x₀} with hI
  have hxm : x₀ ∈ IsLocalRing.maximalIdeal O := mem_max l hl hroot
  have hgen : X - C x₀ ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hinj : ∀ a b : O, Ideal.Quotient.mk I (C a) = Ideal.Quotient.mk I (C b) → a = b := by
    intro a b h
    rw [Ideal.Quotient.eq, ← map_sub] at h
    exact sub_eq_zero.1 (uniq hxm h)
  have hsurj : ∀ f : O⟦X⟧, ∃ c : O, Ideal.Quotient.mk I f = Ideal.Quotient.mk I (C c) := by
    intro f
    obtain ⟨c, q, hq⟩ := decomp hxm f
    refine ⟨c, ?_⟩
    rw [Ideal.Quotient.eq, hq, add_sub_cancel_right]
    exact Ideal.mul_mem_right _ _ hgen
  have hXI : Ideal.Quotient.mk I X = Ideal.Quotient.mk I (C x₀) := by
    rw [Ideal.Quotient.eq]; exact hgen
  have hφX : φ₀ X ∈ I := by
    rw [hφ₀, Fs_mul l hroot X]
    exact Ideal.mul_mem_left _ _ hgen
  have hL2 : ∀ f, Ideal.Quotient.mk I (φ₀ f) = Ideal.Quotient.mk I (C (constantCoeff f)) := by
    intro f
    obtain ⟨h, hh⟩ : X ∣ f - C (constantCoeff f) := by
      rw [PowerSeries.X_dvd_iff]; simp
    rw [Ideal.Quotient.eq, ← algHom_C_eq_C φ₀, ← map_sub, hh, map_mul]
    exact Ideal.mul_mem_right _ _ hφX
  obtain ⟨g₁, hg₁⟩ : X ∣ γ X := PowerSeries.X_dvd_iff.2 h0
  have hg₁c : constantCoeff g₁ = χ := by
    have e : coeff (0 + 1) (γ X) = χ := h1
    rw [hg₁, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at e
    exact e
  obtain ⟨h₂, hh₂⟩ : X ∣ g₁ - C χ := by
    rw [PowerSeries.X_dvd_iff]; simp [hg₁c]
  obtain ⟨d, hd⟩ := hsurj h₂
  obtain ⟨b, hb⟩ := hsurj (γ X)
  have hb' : b = x₀ * (χ + x₀ * d) := by
    apply hinj
    have eg : g₁ = C χ + X * h₂ := by rw [← hh₂]; ring
    rw [← hb, hg₁, eg]
    simp only [map_add, map_mul, hXI, hd]
  have hbroot : (1 + b) ^ l = 1 := by
    have e1 : γ (φ₀ X) = (1 + γ X) ^ l - 1 := by
      simp only [hφ₀, map_sub, map_pow, map_add, map_one]
    have e2 : Ideal.Quotient.mk I (γ (φ₀ X)) = 0 := by
      rw [← hc, hL2, h0, map_zero, map_zero]
    rw [e1] at e2
    have e3 : Ideal.Quotient.mk I ((1 + γ X) ^ l - 1) =
        Ideal.Quotient.mk I (C ((1 + b) ^ l - 1)) := by
      simp only [map_sub, map_pow, map_add, map_one, hb]
    have h3 : (1 + b) ^ l - 1 = 0 := hinj _ _ (by rw [← e3, e2, map_zero, map_zero])
    linear_combination h3
  have hbx : b = x₀ := by
    refine root_eq l hx₀ hroot hbroot (w := χ - 1 + x₀ * d) ?_ ?_
    · refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ hxm)
      exact (Ideal.span_singleton_le_iff_mem _).2 hl hχ
    · rw [hb']; ring
  have hγX : Ideal.Quotient.mk I (γ X) = Ideal.Quotient.mk I (C x₀) := by rw [hb, hbx]
  have hL4 : ∀ f, Ideal.Quotient.mk I (γ f) = Ideal.Quotient.mk I f := by
    intro f
    obtain ⟨c, q, hq⟩ := decomp hxm f
    simp only [hq, map_add, map_mul, map_sub, algHom_C_eq_C γ, hγX, hXI, sub_self, zero_mul,
      zero_add]
  have hXQ : X * Q ≠ 0 := by
    rw [hQ]
    intro h
    have e := congrArg (fun f => coeff 1 f) h
    have hl' : ((l : ℕ) : O) = 0 := by simpa [coeff_one_one_add_X_pow_eq] using e
    exact hp.out.ne_zero (by exact_mod_cast hl')
  have key : X * Q * (g₁ * u * θ) = X * Q * (γ u * φ₀ g₁) := by
    have e1 : γ (X * (u * Q)) = X * g₁ * (u * Q * θ) := by rw [map_mul, hθ, hg₁]
    have e2 : γ (X * (u * Q)) = γ u * (X * Q * φ₀ g₁) := by
      rw [show X * (u * Q) = u * (X * Q) by ring, map_mul, hQ, ← hφ₀, ← hc, hg₁, map_mul]
    calc X * Q * (g₁ * u * θ) = X * g₁ * (u * Q * θ) := by ring
      _ = γ (X * (u * Q)) := e1.symm
      _ = γ u * (X * Q * φ₀ g₁) := e2
      _ = X * Q * (γ u * φ₀ g₁) := by ring
  have key2 := mul_left_cancel₀ hXQ key
  obtain ⟨e, he⟩ := hsurj g₁
  have he1 : e = 1 := by
    have hxe : x₀ * e = x₀ * 1 := by
      apply hinj
      have h := hγX
      rw [hg₁, map_mul, hXI, he] at h
      simpa [map_mul] using h
    exact mul_left_cancel₀ hx₀ hxe
  have hg1 : Ideal.Quotient.mk I g₁ = 1 := by rw [he, he1, map_one, map_one]
  have hπ := congrArg (Ideal.Quotient.mk I) key2
  simp only [map_mul] at hπ
  rw [hL4 u, hL2 g₁, hg₁c, hg1, one_mul] at hπ
  have hθ' : Ideal.Quotient.mk I θ = Ideal.Quotient.mk I (C χ) := (hu.map _).mul_left_cancel hπ
  exact Ideal.Quotient.eq.1 hθ'
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
