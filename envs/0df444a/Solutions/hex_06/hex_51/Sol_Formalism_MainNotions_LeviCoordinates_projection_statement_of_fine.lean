-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.projection_statement_of_fine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:44.726852+00:00
-- url     : https://prove2.me/submissions/6994a2bb-9972-4077-865b-6af7c3696e8f

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_91.hex_8a.Thm_Formalism_MainNotions_LeviCoordinates_projection_facts_of_fine
import Theorems.hex_f4.hex_47.Thm_Formalism_MainNotions_BridgeLemma_hodgeTateFromSandwich_of_admissibility_implication


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A Cb : ℝ) (hn₀ : 1 ≤ n₀) (hC : 46 ≤ Cb) (ha2 : adm2 D)
    (hPC : ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold Cb → X.ProjStep ∧ X.CountedStep)
    (hcu : cu_StepsCusp n₀ A Cb) : HodgeTateFromSandwich D n₀ A Cb :=
  hodgeTateFromSandwich_of_admissibility_implication D n₀ A Cb fun hadm hdec _ => projection_facts_of_fine D n₀ A Cb hn₀ hC ha2 hadm.2.2 hdec hPC hcu
end Formalism.MainNotions.LeviCoordinates
