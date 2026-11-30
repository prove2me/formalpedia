-- Prove2me | Definitions.hex_18.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:39:04.060856+00:00
-- url     : https://prove2.me/theorems/18a11b70-b568-5cc2-8c99-bb0f877f95c9
-- title:
--   Minor Coset Sum Of Lattice Index Hyp Of Tie OK
-- statement:
--   Definitions and structural lemmas for Minor Coset Sum Of Lattice Index Hyp Of Tie OK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean

import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section G
def ccOf (CH Cl : ℝ) : ℝ := 17 + 4 / Cl + 4 * |CH|
end G
section H
variable {D : D7}
end H
end Formalism.MainNotions.KTwoCosetCount
end


