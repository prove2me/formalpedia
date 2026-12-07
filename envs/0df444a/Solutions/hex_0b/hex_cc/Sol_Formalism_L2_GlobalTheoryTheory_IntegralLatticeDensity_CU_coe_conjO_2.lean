-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.coe_conjO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:43.783424+00:00
-- url     : https://prove2.me/submissions/3238a0b7-f543-498f-8493-e72a7fe483e2

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
theorem solution (r : 𝓞 D.host.E) : ((conjO D r : 𝓞 D.host.E) : D.host.E) = D.host.conj r := by 
  rfl
