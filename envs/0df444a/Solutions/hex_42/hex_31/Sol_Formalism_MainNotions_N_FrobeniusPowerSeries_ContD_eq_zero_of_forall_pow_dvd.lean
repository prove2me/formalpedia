-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.eq_zero_of_forall_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:16.58115+00:00
-- url     : https://prove2.me/submissions/430d1fad-c1d9-47a8-95dd-6c790b8433ff

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ContD
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) (F : O⟦X⟧)
    (h : ∀ n : ℕ, C ϖ ^ n ∣ F) : F = 0 := by
  ext m
  rw [map_zero]
  by_contra hne
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
  obtain ⟨G, hG⟩ := h (n + 1)
  have h1 : coeff m F = ϖ ^ (n + 1) * coeff m G := by
    rw [hG, ← map_pow, PowerSeries.coeff_C_mul]
  rw [hu, pow_succ] at h1
  have hϖn : ϖ ^ n ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have h2 : (u : O) = ϖ * coeff m G := by
    apply mul_right_cancel₀ hϖn
    linear_combination h1
  apply hϖ.not_isUnit
  apply isUnit_of_mul_isUnit_left (y := coeff m G)
  rw [← h2]
  exact u.isUnit
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
