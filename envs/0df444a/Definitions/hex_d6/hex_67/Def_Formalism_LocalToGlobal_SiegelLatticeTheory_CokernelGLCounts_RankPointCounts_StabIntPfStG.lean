-- Prove2me | Definitions.hex_d6.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfStG
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfStG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:27:23.455045+00:00
-- url     : https://prove2.me/theorems/d667edd5-92ea-58b5-aac5-126406982091
-- title:
--   Stab Int Pf St G
-- statement:
--   Definitions and structural lemmas for Stab Int Pf St G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfStG.lean

import Mathlib
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj Matrix
variable {K : Type*} [Field K] {N : ℕ} (p : Point K N)
abbrev cv (a : Fin N) : K := pval p.1 a.val
def IsBlockDiagonalMatrix (X : Matrix (Fin N) (Fin N) K) : Prop := ∀ a b : Fin N, blkOf p.1 a.val ≠ blkOf p.1 b.val → X a b = 0
end Formalism.L2.SG.Pf.BlockPermutation


