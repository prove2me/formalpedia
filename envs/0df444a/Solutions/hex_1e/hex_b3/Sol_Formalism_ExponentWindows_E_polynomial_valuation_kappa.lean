-- Prove2me | solution 1 for Formalism.ExponentWindows.E.polynomial_valuation_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:01.191772+00:00
-- url     : https://prove2.me/submissions/7f48e7ae-c07f-4aa4-90cc-3c5239df5f81

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Formalism_DistinguishedUnitIdeals_PhiFreeOfBasis
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Theorems.hex_b3.hex_1c.Thm_Formalism_ExponentWindows_E_polynomial_valuation_window

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open PolynomialValuationLemmas
namespace Formalism.ExponentWindows.E
theorem _root_.solution : PPvalKap := by
  intro O _ u ℓ E kap g h JS JS' hp hV a y a' y' hW hW' hy hy' hk
  have hl2 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    linarith
  have hl : (0 : ℝ) ≤ (E : ℝ) + 1 + 1 / ((ℓ : ℝ) - 1) :=
    add_nonneg (by positivity) (one_div_nonneg.mpr hl2.le)
  have bound : ∀ yy : Fin 3 → ℕ, ∑ m, yy m ≤ 7 * g → kapWin ℓ E 3 yy (2 * h) ≤ kap := by
    intro yy hyy
    have hs : (∑ m, (yy m : ℝ)) ≤ 7 * (g : ℝ) := by exact_mod_cast hyy
    have hm := mul_le_mul_of_nonneg_left hs hl
    unfold kapWin
    push_cast
    nlinarith
  exact polynomial_valuation_window O u ℓ E kap JS JS' hp hV 3 3 a y a' y' (2 * h) (2 * h) hW hW' (bound y hy) (bound y' hy')
end Formalism.ExponentWindows.E
