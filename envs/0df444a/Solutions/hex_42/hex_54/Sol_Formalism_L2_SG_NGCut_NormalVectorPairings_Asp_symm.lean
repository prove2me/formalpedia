-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.Asp_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:54.577153+00:00
-- url     : https://prove2.me/submissions/6c6a5a7b-506d-4c34-8200-2939fdd1b460

import Mathlib
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FvecMemAsp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix
open Formalism.MainNotions.S Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') : Asp F' F = Asp F F' := by
  unfold Asp
  rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm]
end Formalism.L2.SG.NGCut.NormalVectorPairings
