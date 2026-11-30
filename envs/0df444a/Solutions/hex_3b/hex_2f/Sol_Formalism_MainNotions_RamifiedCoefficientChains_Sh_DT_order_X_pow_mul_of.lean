-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.order_X_pow_mul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:34:20.211198+00:00
-- url     : https://prove2.me/submissions/2a5a12a3-3822-45ef-9640-604386453f71

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution {L : Type} [Field L] (N : ℕ) (f : PowerSeries L) (hf : constantCoeff f ≠ 0) :
    (X ^ N * f : PowerSeries L).order = N := by
  have h0 : f.order = 0 := by
    rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
    exact ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_X_pow, h0, add_zero]
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
