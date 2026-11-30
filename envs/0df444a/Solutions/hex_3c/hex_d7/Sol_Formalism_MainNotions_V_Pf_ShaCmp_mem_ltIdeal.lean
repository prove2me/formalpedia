-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.ShaCmp.mem_ltIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:55:20.761391+00:00
-- url     : https://prove2.me/submissions/2b2eed74-f065-428b-8e06-a95d8dbbcdfc

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_bd.Def_Formalism_ConjugateSelfDual_StatementRest
import Definitions.hex_2d.hex_8a.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_PrimesOverExistence_Places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.ShaCmp
variable {K Ω' : Type*} [Field K] [NumberField K] [Field Ω'] [Algebra K Ω'] (A : ValuationSubring Ω')
namespace Formalism.MainNotions.V.Pf.ShaCmp
theorem _root_.solution (x : 𝓞 K) : x ∈ ltIdeal (K := K) A ↔ A.valuation (algebraMap K Ω' (x : K)) < 1 := Iff.rfl
end Formalism.MainNotions.V.Pf.ShaCmp
