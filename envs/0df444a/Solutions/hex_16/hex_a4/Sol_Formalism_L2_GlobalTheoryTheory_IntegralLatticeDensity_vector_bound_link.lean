-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.vector_bound_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:00.218483+00:00
-- url     : https://prove2.me/submissions/1fc4eb0c-b455-4583-9fe8-bb9f37fd4e80

import Mathlib
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_db.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_vector_link_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkVecB :=
  fun D cc hcc δ hδ B => vector_link_holds D cc hcc δ hδ B (SO.stdOK B hcc hδ)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
