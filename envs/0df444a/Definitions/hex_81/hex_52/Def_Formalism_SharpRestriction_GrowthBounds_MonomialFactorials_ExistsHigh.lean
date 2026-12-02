-- Prove2me | Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExistsHigh
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExistsHigh
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T12:22:05.806283+00:00
-- url     : https://prove2.me/theorems/8152dbd2-64b5-5a7b-a940-30997b05e7c3
-- title:
--   Exists High
-- statement:
--   Definitions and structural lemmas for Exists High, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ExistsHigh.lean

import Definitions.hex_a2.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LowerBoundInitialMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
section Eps
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
end Eps
end Formalism.MainNotions.G.SymmetricFormBlocks
end


