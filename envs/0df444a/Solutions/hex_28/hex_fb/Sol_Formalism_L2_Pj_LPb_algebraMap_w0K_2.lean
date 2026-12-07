-- Prove2me | solution 2 for Formalism.L2.Pj.LPb.algebraMap_w0K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:42.014049+00:00
-- url     : https://prove2.me/submissions/9e316a94-d8f5-4ba4-ba2d-f783e66c5c51

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
theorem solution : algebraMap (𝓞 D.host.K) (𝓞 D.host.E) (w0K D) = w0E D := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
