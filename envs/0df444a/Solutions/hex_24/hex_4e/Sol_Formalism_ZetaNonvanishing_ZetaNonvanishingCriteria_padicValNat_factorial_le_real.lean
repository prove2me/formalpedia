-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.padicValNat_factorial_le_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:41.56946+00:00
-- url     : https://prove2.me/submissions/35f65459-f55b-4a3e-b705-096dfa09b0a7

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) :
    (padicValNat ℓ n.factorial : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hpos]
  have h := sub_one_mul_padicValNat_factorial (p := ℓ) n
  have h' : (ℓ - 1) * padicValNat ℓ n.factorial ≤ n := by rw [h]; exact Nat.sub_le _ _
  have h'' : (((ℓ - 1) * padicValNat ℓ n.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast h'
  rw [Nat.cast_mul, Nat.cast_sub hℓ.out.one_le, Nat.cast_one] at h''
  linarith
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
