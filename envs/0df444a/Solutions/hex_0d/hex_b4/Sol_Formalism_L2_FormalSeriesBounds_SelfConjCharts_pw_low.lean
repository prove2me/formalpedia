-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.pw_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:35:04.976134+00:00
-- url     : https://prove2.me/submissions/420868ca-92e5-49f8-9338-bebcbc8a3504

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
import Theorems.hex_a4.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_coeff_subst_X_pow
import Theorems.hex_8c.hex_40.Thm_Formalism_L2_FormalSeriesBounds_coeff_subst_X_pow_of_not_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
open MaximalIdealCongruence MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {γ : κ → PowerSeries C} (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) {n : ℕ} (hn : 0 < n) (i : κ)
    (j : ℕ) (hj : j < n) : PowerSeries.coeff j (pw n γ i) = 0 := by
  unfold pw
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have := coeff_subst_X_pow hn (γ i) 0
    rw [mul_zero] at this
    rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ i]
  · exact coeff_subst_X_pow_of_not_dvd hn _ j (Nat.not_dvd_of_pos_of_lt hj0 hj)
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
