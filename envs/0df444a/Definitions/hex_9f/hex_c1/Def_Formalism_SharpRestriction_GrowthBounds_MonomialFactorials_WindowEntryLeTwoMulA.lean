-- Prove2me | Definitions.hex_9f.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_WindowEntryLeTwoMulA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T12:13:58.054086+00:00
-- url     : https://prove2.me/theorems/9fc18a89-7ffd-572a-b070-ff5bff9671f6
-- title:
--   Window Entry Le Two Mul A
-- statement:
--   Definitions and structural lemmas for Window Entry Le Two Mul A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/WindowEntryLeTwoMulA.lean

import Definitions.hex_04.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegDistsLtG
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
section Deg
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
end Deg
end Formalism.MainNotions.G.SymmetricFormBlocks
end


