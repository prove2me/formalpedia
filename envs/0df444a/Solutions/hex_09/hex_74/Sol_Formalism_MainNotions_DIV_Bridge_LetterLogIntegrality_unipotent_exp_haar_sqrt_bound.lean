-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality.unipotent_exp_haar_sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:32.11167+00:00
-- url     : https://prove2.me/submissions/c58f15ef-85e1-4f87-b80e-da44a1025567

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_b4.hex_d1.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LetterLogIntegrality
import Theorems.hex_28.hex_c2.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_cobX_eq
import Theorems.hex_5d.hex_f7.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_cobY_eq
import Theorems.hex_0c.hex_f0.Thm_Formalism_MainNotions_DIV_Bridge_LetterLogIntegrality_integral_letter_log_exp
import Theorems.hex_9d.hex_09.Thm_Formalism_DworkPowerSeriesWeights_constantCoeff_evenDerivative_eq_zero
import Theorems.hex_1c.hex_52.Thm_Formalism_DworkPowerSeriesWeights_constantCoeff_oddDerivative_eq_zero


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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
theorem _root_.solution (l d : ℕ) [Fact l.Prime] [NeZero d] (be : MvPowerSeries (ZMod d) ℂ_[l])
    (h0 : MvPowerSeries.constantCoeff be = 0) (h : product_zeroth_first_parts.B4 l d be) :
    (Integral (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de1 be))) ∧
      MvPowerSeries.constantCoeff (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de1 be))) = 1) ∧
    (Integral (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de2 be))) ∧
      MvPowerSeries.constantCoeff (MvPowerSeries.subst (letterLog (K := ℂ_[l]) l) (mvExp (de2 be))) = 1) := by
  obtain ⟨hX, hY⟩ := h
  rw [cobX_eq] at hX
  rw [cobY_eq] at hY
  exact ⟨integral_letter_log_exp l d _ (constantCoeff_evenDerivative_eq_zero h0) hX, integral_letter_log_exp l d _ (constantCoeff_oddDerivative_eq_zero h0) hY⟩
end Formalism.MainNotions.DIV.Bridge.LetterLogIntegrality
