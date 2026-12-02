-- Prove2me | solution 2 for Formalism.L2.G.Pend.inWf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:13:23.942605+00:00
-- url     : https://prove2.me/submissions/5427979f-03bb-4d46-9eab-d48068a9b5e0

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_3f.hex_c2.Thm_Formalism_L2_G_Pend_mem_Wp_iff
import Theorems.hex_20.hex_b1.Thm_Formalism_L2_G_Pend_pC_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (x : ℂ_[p]) : InWf x ↔ ∃ z : K0 p, k0ToC p z = x := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw⟩ := (mem_Wp_iff p _).1 hk
    refine ⟨algebraMap (WW p) (K0 p) w / (p : K0 p) ^ k, ?_⟩
    rw [map_div₀, witt_fraction_to_Cp_algebraMap, hw, map_pow, map_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ pC_ne)]
  · rintro ⟨z, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WW p) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 (WittVector.irreducible p (k := kb p))
    refine ⟨k, (mem_Wp_iff p _).2 ⟨a * ((u⁻¹ : (WW p)ˣ) : WW p), ?_⟩⟩
    have hu1 : wToC p (u : WW p) * wToC p ((u⁻¹ : (WW p)ˣ) : WW p) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hu0 : wToC p (u : WW p) ≠ 0 := left_ne_zero_of_mul_eq_one hu1
    rw [map_div₀, witt_fraction_to_Cp_algebraMap, witt_fraction_to_Cp_algebraMap, hu, map_mul, map_mul, map_pow, map_natCast, eq_inv_of_mul_eq_one_right hu1]
    have := pow_ne_zero k (pC_ne (p := p))
    field_simp
end Formalism.L2.G.Pend
