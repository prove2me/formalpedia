-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.L3.conjO_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:07.558624+00:00
-- url     : https://prove2.me/submissions/9b20f8d9-4a65-44c1-bb5b-d087761d7d02

import Definitions.hex_83.hex_2e.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_MassSt
import Mathlib
import Definitions.hex_93.hex_18.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_ExistsSqAbsNormOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem solution (x : 𝓞 K) : ((conjO K x : 𝓞 K) : K) = star (x : K) := by 
  rfl
