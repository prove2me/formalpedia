-- Prove2me | solution 1 for GlobalTheory.T.uniformiser_zpow_mul_unit_exponent_unique
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T02:55:49.582637+00:00
-- url     : https://prove2.me/submissions/280e6061-79cc-4b83-841e-1ceb6c164582

import Mathlib
import Definitions.hex_8f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUnique
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUniqueStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}, Irreducible ϖ → ∀ (a b : ℤ) (w w' : Vˣ), algebraMap V (FractionRing V) ϖ ^ a * algebraMap V (FractionRing V) (w : V) = algebraMap V (FractionRing V) ϖ ^ b * algebraMap V (FractionRing V) (w' : V) → a = b := by
  intro V _ _ _ ϖ hϖ a b w w' h
  have hinj := IsFractionRing.injective V (FractionRing V)
  have hp : algebraMap V (FractionRing V) ϖ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
  have key : ∀ (k : ℕ) (u u' : Vˣ), algebraMap V (FractionRing V) ϖ ^ k *
      algebraMap V (FractionRing V) (u : V) = algebraMap V (FractionRing V) (u' : V) → k = 0 := by
    intro k u u' hk
    rw [← map_pow, ← map_mul] at hk
    have h2 := hinj hk
    have h3 : IsUnit (ϖ ^ k * (u : V)) := h2 ▸ u'.isUnit
    have h4 : IsUnit (ϖ ^ k) := isUnit_of_mul_isUnit_left h3
    by_contra hk0
    exact hϖ.not_isUnit ((isUnit_pow_iff hk0).mp h4)
  rcases le_total a b with hab | hab
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have hb : b = a + k := by omega
    rw [hb, zpow_add₀ hp, zpow_natCast, mul_assoc] at h
    have h' := mul_left_cancel₀ (zpow_ne_zero a hp) h
    have := key k w' w h'.symm
    omega
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have ha : a = b + k := by omega
    rw [ha, zpow_add₀ hp, zpow_natCast, mul_assoc] at h
    have h' := mul_left_cancel₀ (zpow_ne_zero b hp) h
    have := key k w w' h'
    omega
