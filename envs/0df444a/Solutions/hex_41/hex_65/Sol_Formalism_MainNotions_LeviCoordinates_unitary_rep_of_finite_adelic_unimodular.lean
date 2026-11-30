-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.unitary_rep_of_finite_adelic_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:23.2442+00:00
-- url     : https://prove2.me/submissions/9b6e9676-d745-428b-9b03-c943307247c2

import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_32.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_UnitaryRepUnimodularOfFiniteVolume
import Theorems.hex_20.hex_4c.Thm_Formalism_MainNotions_LeviCoordinates_adelic_regular_rep_unitary_continuous
import Theorems.hex_c9.hex_bd.Thm_Formalism_MainNotions_LeviCoordinates_LocFinF_of_e
import Theorems.hex_ce.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_RegData_of_HypB
import Theorems.hex_6b.hex_e5.Thm_Formalism_MainNotions_LeviCoordinates_UnimodA_of_UnimodF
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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hu : UnimodF X) (h1 : X.e 1 ≠ 0) : RepA X :=
  adelic_regular_rep_unitary_continuous X (RegData_of_HypB X hX) (UnimodA_of_UnimodF X hu) (LocFinF_of_e X hX h1)
end Formalism.MainNotions.LeviCoordinates
