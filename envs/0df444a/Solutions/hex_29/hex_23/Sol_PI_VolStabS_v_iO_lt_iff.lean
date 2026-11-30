-- Prove2me | solution 1 for PI.VolStabS.v_iO_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:05.09424+00:00
-- url     : https://prove2.me/submissions/ba94662a-730b-44a1-b340-ac8d3bb47eda

import Mathlib
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
import Theorems.hex_2e.hex_d2.Thm_PI_VolStabS_vcoe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace PI.VolStabS
theorem _root_.solution (a : 𝓞 F) : Valued.v (iO v a) < 1 ↔ a ∈ v.asIdeal := by
  rw [vcoe]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem v a
end PI.VolStabS
