-- Prove2me | solution 1 for GroundTheory.LocalField.exists_lowerIndex_eq_herbrandPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:53:14.668061+00:00
-- url     : https://prove2.me/submissions/bc351ab2-3434-49cf-8c47-91a88854d093

import Mathlib
import Definitions.hex_da.hex_e7.Def_GroundTheory_LocalFields_HerbrandFunction
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Theorems.hex_70.hex_db.Thm_GroundTheory_LocalField_natCast_toNat_min
import Theorems.hex_7a.hex_30.Thm_GroundTheory_LocalField_cast_toNat_min
import Theorems.hex_ab.hex_87.Thm_GroundTheory_LocalField_card_lowerRamificationGroup_zero
import Theorems.hex_55.hex_8f.Thm_GroundTheory_LocalField_exists_eq_mul_restrictScalars_of_restrictNormalHom_eq
import Theorems.hex_20.hex_56.Thm_GroundTheory_LocalField_exists_lowerIndex_mul_eq_min
import Theorems.hex_ef.hex_f3.Thm_GroundTheory_LocalField_herbrandPhi_eq_sum_lowerIndex
import Theorems.hex_0f.hex_e4.Thm_GroundTheory_LocalField_lowerIndex_ne_top
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_49.hex_1b.Thm_GroundTheory_LocalField_ramificationIndex_mul_lowerIndex_restrictNormalHom
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos
import Theorems.hex_24.hex_78.Thm_GroundTheory_LocalField_restrictNormalHom_restrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.lowerIndex_one



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L] (M : IntermediateField K L) [IsGalois K M]
namespace GroundTheory.LocalField
theorem _root_.solution (σ : L ≃ₐ[K] L) :
    ∃ σ₀ : L ≃ₐ[K] L,
      AlgEquiv.restrictNormalHom M σ₀ = AlgEquiv.restrictNormalHom M σ ∧
      (∀ τ : L ≃ₐ[M] L, lowerIndex K L (σ * τ.restrictScalars K) ≤ lowerIndex K L σ₀) ∧
      (∀ τ : L ≃ₐ[M] L, lowerIndex K L (σ₀ * τ.restrictScalars K) =
        min (lowerIndex M L τ) (lowerIndex K L σ₀)) ∧
      (AlgEquiv.restrictNormalHom M σ = 1 → lowerIndex K L σ₀ = ⊤) ∧
      (AlgEquiv.restrictNormalHom M σ ≠ 1 → ∃ m k : ℕ, lowerIndex K L σ₀ = m ∧
        lowerIndex K M (AlgEquiv.restrictNormalHom M σ) = k ∧
        (k : ℝ) = herbrandPhi M L ((m : ℝ) - 1) + 1) := by
  obtain ⟨τ₀, hmax, hmin⟩ := exists_lowerIndex_mul_eq_min M σ
  set σ₀ := σ * τ₀.restrictScalars K with hσ₀
  have hres : AlgEquiv.restrictNormalHom M σ₀ = AlgEquiv.restrictNormalHom M σ := by
    rw [hσ₀, map_mul, restrictNormalHom_restrictScalars, mul_one]
  refine ⟨σ₀, hres, hmax, hmin, ?_, ?_⟩
  · intro h1
    obtain ⟨τ', hτ'⟩ := exists_eq_mul_restrictScalars_of_restrictNormalHom_eq M (σ := 1) (ρ := σ)
      (by rw [h1, map_one])
    have hm : τ'.restrictScalars K * (τ'⁻¹).restrictScalars K = 1 :=
      AlgEquiv.ext fun x ↦ τ'.apply_symm_apply x
    have := hmax τ'⁻¹
    rwa [← hτ', one_mul, hm, lowerIndex_one, top_le_iff] at this
  · intro hs
    have hσ₀1 : σ₀ ≠ 1 := fun h ↦ hs (by rw [← hres, h, map_one])
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (lowerIndex_ne_top hσ₀1)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lowerIndex_ne_top hs)
    refine ⟨m, k, hm.symm, hk.symm, ?_⟩
    have hsum := ramificationIndex_mul_lowerIndex_restrictNormalHom M σ₀
    rw [hres, ← hk] at hsum
    simp_rw [hmin, ← hm] at hsum
    have hconv : (∑ τ : L ≃ₐ[M] L, min (lowerIndex M L τ) (m : ℕ∞)) =
        ((∑ τ : L ≃ₐ[M] L, (min (lowerIndex M L τ) (m : ℕ∞)).toNat : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      simp_rw [natCast_toNat_min]
    rw [hconv, ← Nat.cast_mul, Nat.cast_inj] at hsum
    have hsumR : (ramificationIndex M L : ℝ) * k =
        ∑ τ : L ≃ₐ[M] L, enatMin (lowerIndex M L τ) (m : ℝ) := by
      simp_rw [← cast_toNat_min]
      exact_mod_cast hsum
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hphi := herbrandPhi_eq_sum_lowerIndex (K := M) (L := L) (u := (m : ℝ) - 1) (by linarith)
    rw [sub_add_cancel, card_lowerRamificationGroup_zero M L, ← hsumR] at hphi
    have he : (0 : ℝ) < ramificationIndex M L := by exact_mod_cast ramificationIndex_pos M L
    rw [hphi]
    field_simp
    ring
end GroundTheory.LocalField
