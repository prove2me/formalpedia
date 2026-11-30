-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.projection_count_cusp_of_finite_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:43.523789+00:00
-- url     : https://prove2.me/submissions/2f965364-94be-4da3-9dfc-2af8611b9419

import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Theorems.hex_fa.hex_ea.Thm_Formalism_MainNotions_LeviCoordinates_projection_count_cusp_of_unimodular
import Theorems.hex_ce.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_RegData_of_HypB
import Theorems.hex_e6.hex_ba.Thm_Formalism_MainNotions_LeviCoordinates_UnimodF_of_UnimodA
import Theorems.hex_ff.hex_1e.Thm_Formalism_MainNotions_LeviCoordinates_adelic_unimodular_of_finite_covolume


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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {n₀ : ℕ} {A C : ℝ}
    (hred : ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold C → RepA X → UnimodF X → X.ProjStep ∧ X.CountedStep ∧ X.CuspStep)
    (hV : ∀ X : CData, X.HypB n₀ A → X.FinVol) : StepsB n₀ A C :=
  projection_count_cusp_of_unimodular hred fun X hX =>
    UnimodF_of_UnimodA X (adelic_unimodular_of_finite_covolume X (RegData_of_HypB X hX) (hV X hX))
end Formalism.MainNotions.LeviCoordinates
