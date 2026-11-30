-- Prove2me | Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:08:55.112109+00:00
-- url     : https://prove2.me/theorems/655a827d-7434-5e42-bb06-cbc6557851cd
-- title:
--   Not Singular Of Central
-- statement:
--   Definitions and structural lemmas for Not Singular Of Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
namespace Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
structure GainBoundConstants (K : Consts) (Ce C bo : ℝ) : Prop where
  C3 : 3 ≤ C
  Cdl1 : 2 * K.dl1 + Ce ≤ C
  Cdl2 : 4 * K.dl2 ≤ C
  bo0 : 0 ≤ bo
end Formalism.MainNotions.AuxBlock8.Pf
end


