-- Prove2me | Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:55.374329+00:00
-- url     : https://prove2.me/theorems/d85c25cc-d10c-5dbf-a552-9bef821663f2
-- title:
--   Under Smul Of Fix
-- statement:
--   Definitions and structural lemmas for Under Smul Of Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
namespace GlobalTheory.PlaceOverPair
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
end GlobalTheory.PlaceOverPair


