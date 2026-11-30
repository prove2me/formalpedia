-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.projection_and_count_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:45:13.380133+00:00
-- url     : https://prove2.me/submissions/94982b19-3b29-4047-8bad-6af13943de18

import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Definitions.hex_f3.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjDensUpper
import Definitions.hex_d4.hex_39.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous
import Theorems.hex_9d.hex_63.Thm_Formalism_MainNotions_LeviCoordinates_pj_schurS
import Theorems.hex_39.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_pj_main
import Theorems.hex_30.hex_a8.Thm_Formalism_MainNotions_LeviCoordinates_pj_sepF
import Theorems.hex_31.hex_69.Thm_Formalism_MainNotions_LeviCoordinates_pj_tensRep
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (hph : Integrable (phOf X.I X.σ X.w) (muInf X)) (hR : RepA X) (hUm : UnimodF X) :
    X.ProjStep ∧ X.CountedStep :=
  pj_main D h1 X hX hph hR hUm (pj_sepF X hX) (pj_tensRep X hX) (pj_schurS D h1 X hX)
end Formalism.MainNotions.LeviCoordinates
