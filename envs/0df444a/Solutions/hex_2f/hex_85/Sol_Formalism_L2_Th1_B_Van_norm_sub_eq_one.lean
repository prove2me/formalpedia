-- Prove2me | solution 1 for Formalism.L2.Th1.B.Van.norm_sub_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:46.10575+00:00
-- url     : https://prove2.me/submissions/8005e88d-8393-4515-a19e-8b11dc51e49b

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_ad.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BiextensionFormalMulMul
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_TwoAdicScalarConditions
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Van
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.G (unitBall)
open Formalism.L2.Th1.C (IsLogPair mulBy EndInt PhNormAt IsBinomScalar FGInt LG)
namespace Formalism.L2.Th1.B.Van
theorem _root_.solution {b b' : ℤ_[2]} (hb : ‖b‖ = 1) (hb' : ‖b'‖ < 1) : ‖b - b'‖ = 1 := by
  have h1 : ‖b - b'‖ ≤ max ‖b‖ ‖b'‖ := by
    have h3 := PadicInt.nonarchimedean b (-b')
    rwa [norm_neg, ← sub_eq_add_neg] at h3
  have h2 : ‖b‖ ≤ max ‖b - b'‖ ‖b'‖ := by
    have h3 := PadicInt.nonarchimedean (b - b') b'
    rwa [sub_add_cancel] at h3
  rw [hb] at h1 h2
  rcases le_total ‖b - b'‖ ‖b'‖ with h | h
  · rw [max_eq_right h] at h2
    linarith
  · rw [max_eq_left (by linarith)] at h1
    rw [max_eq_left h] at h2
    linarith
end Formalism.L2.Th1.B.Van
