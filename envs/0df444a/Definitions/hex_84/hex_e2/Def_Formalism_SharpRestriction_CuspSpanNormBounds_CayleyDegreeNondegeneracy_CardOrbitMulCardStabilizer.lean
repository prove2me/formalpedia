-- Prove2me | Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:40:50.726799+00:00
-- url     : https://prove2.me/theorems/84e2cb15-44ba-4912-99d3-068175cb652e
-- title:
--   Card Orbit Mul Card Stabilizer
-- statement:
--   Definitions and structural lemmas for Card Orbit Mul Card Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean

import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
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
section Abstract
open MulAction
variable {Γ 𝒳 𝒴 : Type} [Group Γ] [MulAction Γ 𝒳] [MulAction Γ 𝒴]
end Abstract
end Formalism.MainNotions.BridgeLemma₂
end


