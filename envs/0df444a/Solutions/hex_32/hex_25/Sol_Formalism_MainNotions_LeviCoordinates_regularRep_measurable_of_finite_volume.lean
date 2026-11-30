-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.regularRep_measurable_of_finite_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:15.502442+00:00
-- url     : https://prove2.me/submissions/c85c04a2-1f03-4bda-a36b-6df92596ab81

import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_83.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrRightOfFinite
import Definitions.hex_44.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelConditionsIffWithoutRegularRep
import Theorems.hex_ff.hex_1e.Thm_Formalism_MainNotions_LeviCoordinates_adelic_unimodular_of_finite_covolume
import Theorems.hex_ac.hex_f2.Thm_Formalism_MainNotions_LeviCoordinates_regularRep_isometric_weaklyMeasurable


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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hd : RegData X) (hV : X.FinVol) : X.RegRep :=
  regularRep_isometric_weaklyMeasurable X hd (adelic_unimodular_of_finite_covolume X hd hV)
end Formalism.MainNotions.LeviCoordinates
