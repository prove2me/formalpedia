-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.card_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:11.899668+00:00
-- url     : https://prove2.me/submissions/3d7b57e9-9488-4b10-a240-2fdcce1c82b8

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution {H L : Type} [Group H] [Group L] (π : H →* L) (hπ : Function.Surjective π)
    (M : Subgroup L) : Nat.card (M.comap π) * Nat.card L = Nat.card M * Nat.card H := by
  have h1 := Subgroup.card_mul_index (M.comap π)
  have h2 := Subgroup.card_mul_index M
  rw [Subgroup.index_comap_of_surjective M hπ] at h1
  rw [← h1, ← h2]
  ring
end GlobalTheory.Shin.HcAssoc
