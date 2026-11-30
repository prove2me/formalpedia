-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.invariant_subst_iff_card_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:23.056164+00:00
-- url     : https://prove2.me/submissions/0c027b38-5f22-4106-914b-fde3cb0a9218

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_25.hex_a4.Thm_DualFramesAlt_EigenUniformiser_omega_pow_card
import Theorems.hex_2d.hex_42.Thm_DualFramesAlt_EigenUniformiser_constantCoeff_eigen_uniformiser
import Theorems.hex_df.hex_ca.Thm_DualFramesAlt_EigenUniformiser_isUnit_coeff_one_eigen_uniformiser
import Theorems.hex_e1.hex_a7.Thm_DualFramesAlt_EigenUniformiser_rho_subst_uniformiser
import Theorems.hex_87.hex_87.Thm_DualFramesAlt_EigenUniformiser_subst_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (g : PowerSeries O) :
    (∀ δ, D.ρ δ (PowerSeries.subst (pi1 D hs) g) = PowerSeries.subst (pi1 D hs) g) ↔
      ∀ k, coeff k g ≠ 0 → Fintype.card Δ ∣ k := by
  constructor
  · intro H k hk
    obtain ⟨δ₀, hδ₀⟩ := IsCyclic.exists_generator (α := Δ)
    have h := H δ₀
    rw [rho_subst_uniformiser] at h
    have h2 := congrArg (coeff k)
      (subst_injective (constantCoeff_eigen_uniformiser D hs) (isUnit_coeff_one_eigen_uniformiser D hs) h)
    rw [coeff_rescale] at h2
    have h3 : (((D.ω δ₀ : Oˣ) : O) ^ k - 1) * coeff k g = 0 := by
      rw [sub_mul, h2, one_mul, sub_self]
    have h4 : ((D.ω δ₀ : Oˣ) : O) ^ k = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hk)
    have h5 : δ₀ ^ k = 1 := by
      apply D.hω
      rw [map_pow, map_one]
      ext
      rw [Units.val_pow_eq_pow_val, h4, Units.val_one]
    have h6 := orderOf_dvd_of_pow_eq_one h5
    rw [orderOf_eq_card_of_forall_mem_zpowers hδ₀] at h6
    simpa [Nat.card_eq_fintype_card] using h6
  · intro H δ
    rw [rho_subst_uniformiser]
    congr 1
    ext k
    rw [coeff_rescale]
    by_cases hk : coeff k g = 0
    · rw [hk, mul_zero]
    · obtain ⟨t, rfl⟩ := H k hk
      rw [pow_mul, omega_pow_card, one_pow, one_mul]
end DualFramesAlt.EigenUniformiser
