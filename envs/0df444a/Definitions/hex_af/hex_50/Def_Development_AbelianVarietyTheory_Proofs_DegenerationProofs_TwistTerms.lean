-- Prove2me | Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T12:45:16.870995+00:00
-- url     : https://prove2.me/theorems/af506d7a-b9fe-45ce-be66-d73d03dad388
-- title:
--   Twist Terms
-- statement:
--   Definitions and structural lemmas for Twist Terms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistTerms.lean

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
namespace GlobalTheory.Ex
namespace NumD
variable {O : Type} [CommRing O] (N : NumD O)
end NumD
end GlobalTheory.Ex


