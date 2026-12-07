-- Prove2me | solution 2 for Formalism.L2.Pj.algebraMap_conj_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:12.954826+00:00
-- url     : https://prove2.me/submissions/f0f191c5-81b3-43ed-9611-beabc65a489e

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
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
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarHermitianHost
theorem solution (D : D7) (z : 𝓞 D.host.E) :
    algebraMap (𝓞 D.host.E) D.host.E (D.host.conj • z) = D.host.conj (algebraMap (𝓞 D.host.E) D.host.E z) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
