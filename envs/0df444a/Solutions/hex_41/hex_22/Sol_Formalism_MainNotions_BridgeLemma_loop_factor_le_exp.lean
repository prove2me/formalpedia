-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.loop_factor_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:02.80374+00:00
-- url     : https://prove2.me/submissions/b11255d0-13c8-4805-8c3f-aa5f7770dab8

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k f L c : ℝ) (hkL : 512 * L ≤ k) (hf : 2 ≤ f) (hL : 1 < L) (hc : 1 ≤ c * Real.log k) :
    Real.exp (-(c * k * f * Real.log k)) ≤ Real.exp (-(22 * L)) := by
  apply Real.exp_le_exp.mpr
  have hk0 : 0 ≤ k := by linarith
  have hkf : 0 ≤ k * f := mul_nonneg hk0 (by linarith)
  have e : c * k * f * Real.log k = (c * Real.log k) * (k * f) := by ring
  have h1 := mul_le_mul_of_nonneg_right hc hkf
  have h2 := mul_le_mul_of_nonneg_left hf hk0
  rw [e]
  linarith
end Formalism.MainNotions.BridgeLemma
