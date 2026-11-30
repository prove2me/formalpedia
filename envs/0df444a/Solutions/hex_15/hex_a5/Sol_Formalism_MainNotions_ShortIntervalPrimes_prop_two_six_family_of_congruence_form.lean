-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.prop_two_six_family_of_congruence_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:08:22.80625+00:00
-- url     : https://prove2.me/submissions/2c32d5a9-fe3b-4710-a67c-22184ff50d70

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Theorems.hex_be.hex_2e.Thm_Formalism_MainNotions_ShortIntervalPrimes_prop_two_six_of_congruence_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField Filter Topology MeasureTheory
variable {eps : ℝ}
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (Fm : FamP eps) (h : FamilyPropTwoSixCongruenceForm Fm) : Conclusion6Family Fm := by
  obtain ⟨c, hc, x0, hx0, hall⟩ := h
  exact ⟨c, hc, x0, hx0, fun x hx i => prop_two_six_of_congruence_form _ _ _ _ (hall x hx i)⟩
end Formalism.MainNotions.ShortIntervalPrimes
