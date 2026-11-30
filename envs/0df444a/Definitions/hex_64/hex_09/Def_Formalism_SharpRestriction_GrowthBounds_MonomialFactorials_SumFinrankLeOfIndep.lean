-- Prove2me | Definitions.hex_64.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SumFinrankLeOfIndep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:42.828833+00:00
-- url     : https://prove2.me/theorems/640955a2-2d60-5d7d-a538-e5d4536729d5
-- title:
--   Sum Finrank Le Of Indep
-- statement:
--   Definitions and structural lemmas for Sum Finrank Le Of Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SumFinrankLeOfIndep.lean

import Definitions.hex_12.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestSumSpan
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
import Definitions.hex_5c.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationOverZpHolds
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect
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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
end Formalism.MainNotions.G.SymmetricFormBlocks
end


