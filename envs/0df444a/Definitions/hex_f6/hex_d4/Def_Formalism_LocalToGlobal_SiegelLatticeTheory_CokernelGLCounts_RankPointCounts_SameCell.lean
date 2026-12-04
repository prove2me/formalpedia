-- Prove2me | Definitions.hex_f6.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SameCell
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SameCell
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:10:47.317468+00:00
-- url     : https://prove2.me/theorems/f6d4c712-0d45-5cec-8e7a-ef215d1324a2
-- title:
--   Same Cell
-- statement:
--   Definitions and structural lemmas for Same Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SameCell.lean

import Mathlib
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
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
open Module Matrix
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
section Sg
variable {K : Type*} [Field K] {r : ℕ}
def Sg (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.diagonal fun b => (-1) ^ (r - b.val)
end Sg
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end Formalism.L2.SG.NGCut.NormalVectorPairings


