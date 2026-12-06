-- Prove2me | solution 2 for GlobalTheory.T.amplitude_le_mass_secondType_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:35.081159+00:00
-- url     : https://prove2.me/submissions/2d5dd88f-ac5b-449c-8ad2-acdf99150ec7

import Mathlib
import Definitions.hex_fa.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeLeMassSecondTypeFamily
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeLeMassSecondTypeFamilyStatement
import Theorems.hex_8c.hex_5d.Thm_GlobalTheory_HL_AmpCancel_amp_le_mass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), 4 * r + 7 ≤ k → ∀ (β J βJ : ℕ) (d : S.Datum), ENNReal.ofReal (‖S.amp d (S.InFF β J βJ d)‖) ≤ ENNReal.ofReal (7 * (S.q : ℝ) ^ (1 - ((k : ℤ) - 2 * r - 3))) * S.mass d (S.InFF β J βJ d) := by
  first | exact @GlobalTheory.HL.AmpCancel.amp_le_mass | exact GlobalTheory.HL.AmpCancel.amp_le_mass | (intros; apply GlobalTheory.HL.AmpCancel.amp_le_mass <;> assumption)
end _root_.GlobalTheory.T
