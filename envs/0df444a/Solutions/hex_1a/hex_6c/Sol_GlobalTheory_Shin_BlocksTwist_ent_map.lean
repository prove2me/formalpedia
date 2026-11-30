-- Prove2me | solution 1 for GlobalTheory.Shin.BlocksTwist.ent_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:23:53.298822+00:00
-- url     : https://prove2.me/submissions/682639ad-ffb7-48f2-b607-82e62aea5059

import Mathlib
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjection
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_61.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlocksTwistedConjBlockUpperTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.BlocksTwist
namespace GlobalTheory.Shin.BlocksTwist
theorem _root_.solution {F : Type} [Field F] (t : F →+* F) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (i j : ℕ) :
    ent (M.map t) i j = t (ent M i j) := by
  unfold ent
  split_ifs <;> simp
end GlobalTheory.Shin.BlocksTwist
