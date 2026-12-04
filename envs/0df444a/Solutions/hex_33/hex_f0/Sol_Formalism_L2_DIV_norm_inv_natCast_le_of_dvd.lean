-- Prove2me | solution 1 for Formalism.L2.DIV.norm_inv_natCast_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:03:12.038827+00:00
-- url     : https://prove2.me/submissions/7eb976e6-f929-4646-942d-2c3a9fde6e6b

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_ba.hex_30.Thm_Formalism_DworkPowerSeriesWeights_norm_l_pos
import Theorems.hex_11.hex_da.Thm_Formalism_DworkPowerSeriesWeights_norm_natCast_eq_pow_padicValNat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
namespace Formalism.L2.DIV
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] {c D : ℕ} (hD : D ≠ 0) (hc : c ∣ D) :
    ‖((c : ℕ) : ℂ_[l])⁻¹‖ ≤ ‖(l : ℂ_[l])‖ ^ (-(padicValNat l D : ℝ)) := by
  have h0 := norm_l_pos l
  have h1 := norm_l_lt_one l
  have hc0 : c ≠ 0 := fun h => hD (by rw [h] at hc; exact Nat.eq_zero_of_zero_dvd hc)
  have hle : padicValNat l c ≤ padicValNat l D :=
    (padicValNat_dvd_iff_le hD).1 (dvd_trans pow_padicValNat_dvd hc)
  rw [norm_inv, norm_natCast_eq_pow_padicValNat hl.out h1 hc0, Real.rpow_neg h0.le, Real.rpow_natCast]
  exact inv_anti₀ (pow_pos h0 _) (pow_le_pow_of_le_one h0.le h1.le hle)
end Formalism.L2.DIV
