-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PB.subst_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:56:59.296364+00:00
-- url     : https://prove2.me/submissions/1d96fbbc-2166-414e-9358-4ca10005aa79

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
section Ext
variable {R S : Type*} [CommRing R] [CommRing S]
end Ext
section Inj
variable {R : Type*} [CommRing R] [IsDomain R]
private theorem constantCoeff_algHom_apply_of_constantCoeff_X {R : Type*} [CommRing R] (ψ : R⟦X⟧ →ₐ[R] R⟦X⟧)
    (h0 : constantCoeff (ψ X) = 0) (F : R⟦X⟧) : constantCoeff (ψ F) = constantCoeff F := by
  obtain ⟨G, hG⟩ : (X : R⟦X⟧) ∣ F - C (constantCoeff F) := by
    rw [PowerSeries.X_dvd_iff, _root_.map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hF : F = C (constantCoeff F) + X * G := by rw [← hG]; ring
  rw [hF]
  first
  | simp only [_root_.map_add, _root_.map_mul, powerSeries_algHom_C, h0, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_mul, add_zero]
  | simp [powerSeries_algHom_C, h0]
private theorem powerSeries_algHom_injective_of_X_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (ψ : R⟦X⟧ →ₐ[R] R⟦X⟧) (h0 : constantCoeff (ψ X) = 0) (hne : ψ X ≠ 0) :
    Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  by_contra hF0
  have hex : ∃ n, coeff n F ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF0 (PowerSeries.ext fun n => by rw [h n, _root_.map_zero])
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, coeff n F ≠ 0 ∧ ∀ i < n, coeff i F = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by
      by_contra h
      exact Nat.find_min hex hi h⟩
  obtain ⟨U, hU⟩ : (X : R⟦X⟧) ^ n ∣ F := PowerSeries.X_pow_dvd_iff.mpr hmin
  have hU0 : constantCoeff U ≠ 0 := by
    intro h
    apply hn
    rw [hU]
    first
    | rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
    | simp [PowerSeries.coeff_X_pow_mul', h]
    | (rw [mul_comm]; simpa [h] using PowerSeries.coeff_mul_X_pow U n 0)
  have hψU : ψ U ≠ 0 := by
    intro h
    apply hU0
    rw [← constantCoeff_algHom_apply_of_constantCoeff_X ψ h0 U, h, _root_.map_zero]
  rw [hU, _root_.map_mul, _root_.map_pow] at hF
  exact mul_ne_zero (pow_ne_zero _ hne) hψU hF
end Inj
section Shift
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht
end Shift
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
theorem _root_.solution {a : R⟦X⟧} (ha0 : constantCoeff a = 0) (hane : a ≠ 0) :
    Function.Injective (substAlgHom (HasSubst.of_constantCoeff_zero' ha0) : R⟦X⟧ →ₐ[R] R⟦X⟧) := by
  refine powerSeries_algHom_injective_of_X_ne_zero _ ?_ ?_
  · rw [substAlgHom_X_eq]
    exact ha0
  · rw [substAlgHom_X_eq]
    exact hane
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB
