-- Prove2me | solution 1 for GlobalTheory.T.sumData_mass_be_eq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:03.227372+00:00
-- url     : https://prove2.me/submissions/46460192-4320-4752-841c-ddb63cc16897

import Mathlib
import Definitions.hex_12.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLe
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_20.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassDefectOrderLeStatement
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_DefectShare_mass_defect_order_le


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
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), 4 * r + 7 ≤ k → ∀ β : ℕ, 1 ≤ β → (S.sumData fun d => S.mass d fun Λ => S.be d Λ = β) ≤ ENNReal.ofReal ((4 * S.Hp ^ (4 * (r + 1))) * ((β : ℝ) ^ (k - 1))⁻¹) * S.nn := by
  first | exact @GlobalTheory.DefectShare.mass_defect_order_le | exact GlobalTheory.DefectShare.mass_defect_order_le | (intros; apply GlobalTheory.DefectShare.mass_defect_order_le <;> assumption)
end _root_.GlobalTheory.T
