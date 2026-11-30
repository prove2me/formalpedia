-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.cancel_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:36:03.760321+00:00
-- url     : https://prove2.me/submissions/e68b558a-81bf-4f91-abc5-81416e9420d5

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
variable {L : Type} [Field L]
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution {r : ℕ} (Em E0 Xm X0 Bl : Matrix (Fin r) (Fin r) (PowerSeries L)) (nE : Fin r → ℕ)
    (hE : ∀ a c, Em a c = X ^ nE a * E0 a c) (hX : ∀ a c, Xm a c = X ^ nE a * X0 a c)
    (hmul : Xm = Em * Bl) (hX0 : constantCoeff X0.det ≠ 0) : constantCoeff E0.det ≠ 0 := by
  have h0 : X0 = E0 * Bl := by
    refine Matrix.ext fun a c => ?_
    apply mul_left_cancel₀ (pow_ne_zero (nE a) (PowerSeries.X_ne_zero (R := L)))
    rw [← hX, hmul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hE]; ring
  rw [h0, Matrix.det_mul, map_mul] at hX0
  exact left_ne_zero_of_mul hX0
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
