-- Prove2me | solution 2 for PI.VolStabS.v_iO_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T09:53:39.606469+00:00
-- url     : https://prove2.me/submissions/796dc53f-1dcd-4c6b-8904-cb7c52868e9d

import Mathlib
import Definitions.hex_37.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnifVSpec
import Definitions.hex_a5.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntRes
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

theorem solution (a : 𝓞 F) : Valued.v (iO v a) ≤ 1 := by
  rw [show iO v a = ((a : F) : Fv F v) from rfl, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_le_one a

