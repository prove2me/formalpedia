-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFin.cmap_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:56.880578+00:00
-- url     : https://prove2.me/submissions/1e566ee2-6d89-4ac5-84ce-7ed51361411f

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Theorems.hex_81.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_unit_end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieFin
theorem _root_.solution {R : Type} [CommRing R] {g g' t : R} (h : g ∣ g') (ht : g' = g * t) :
    IsLocalizedModule (Submonoid.powers t) (cmap h).toLinearMap := by
  subst ht
  have hgB : IsUnit (algebraMap R (Localization.Away (g * t)) g) := unit_of_dvd h
  have htB : IsUnit (algebraMap R (Localization.Away (g * t)) t) := unit_of_dvd (dvd_mul_left t g)
  have hgA : IsUnit (algebraMap R (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
  have hc : ∀ r, cmap h (algebraMap R (Localization.Away g) r) = algebraMap R (Localization.Away (g * t)) r :=
    (cmap h).commutes
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine unit_end (A := Localization.Away (g * t)) ?_
    simpa using htB.pow n
  · intro y
    obtain ⟨n, a, hy⟩ := IsLocalization.Away.surj (g * t) y
    refine ⟨(IsLocalization.mk' (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g),
      ⟨t ^ n, n, rfl⟩), ?_⟩
    have hmk := IsLocalization.mk'_spec (Localization.Away g) a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
    have h1 := congrArg (cmap h) hmk
    rw [map_mul, hc, hc] at h1
    simp only at h1
    change t ^ n • y = cmap h _
    refine (hgB.pow n).mul_right_cancel ?_
    rw [Algebra.smul_def]
    rw [map_pow] at h1 ⊢
    rw [h1, ← hy, map_mul, mul_pow]
    ring
  · intro x₁ x₂ he
    have hz : cmap h (x₁ - x₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact he
    obtain ⟨n, a, hy⟩ := IsLocalization.Away.surj g (x₁ - x₂)
    have h0 : algebraMap R (Localization.Away (g * t)) a = 0 := by
      have h1 := congrArg (cmap h) hy
      rw [map_mul, hz, zero_mul, hc] at h1
      exact h1.symm
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (g * t)) _ a).1 h0
    refine ⟨⟨t ^ k, k, rfl⟩, ?_⟩
    change t ^ k • x₁ = t ^ k • x₂
    rw [← sub_eq_zero, ← smul_sub]
    have h2 : algebraMap R (Localization.Away g) ((g * t) ^ k * a) = 0 := by
      simp only at hk
      rw [hk, map_zero]
    refine ((hgA.pow (k + n)).mul_left_eq_zero).1 ?_
    rw [Algebra.smul_def, map_mul, map_pow, map_mul, mul_pow, ← hy] at *
    rw [pow_add]
    linear_combination h2
end GlobalTheory.CompanionTheory.Ar.LieFin
