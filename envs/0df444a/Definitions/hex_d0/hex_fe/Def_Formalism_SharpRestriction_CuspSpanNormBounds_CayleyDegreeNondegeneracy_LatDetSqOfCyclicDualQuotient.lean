-- Prove2me | Definitions.hex_d0.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatDetSqOfCyclicDualQuotient
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatDetSqOfCyclicDualQuotient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:22:29.683417+00:00
-- url     : https://prove2.me/theorems/d0fe4be0-de3b-4514-bd50-692e416fc326
-- title:
--   Lat Det Sq Of Cyclic Dual Quotient
-- statement:
--   Definitions and structural lemmas for Lat Det Sq Of Cyclic Dual Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/LatDetSqOfCyclicDualQuotient.lean

import Definitions.hex_5f.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ForPrimeFlagLattice
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LatticeGluingRadicals
section Loc
variable {E : Type} [Field E] [NumberField E]
def quotientSpanToQuotientPrime (P : Ideal (𝓞 E)) (t : 𝓞 E) (ht : t ∈ P) : (𝓞 E ⧸ Ideal.span {t}) →ₗ[𝓞 E] (𝓞 E ⧸ P) :=
  Submodule.mapQ (Ideal.span {t}) P LinearMap.id ((Ideal.span_singleton_le_iff_mem _).2 ht)
end Loc
section Idx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
end Idx
section Record
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Record
end Formalism.MainNotions.BridgeLemma₂
end


