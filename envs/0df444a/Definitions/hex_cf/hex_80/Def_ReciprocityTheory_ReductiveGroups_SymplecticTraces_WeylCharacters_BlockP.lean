-- Prove2me | Definitions.hex_cf.hex_80.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
-- name    : ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:43:49.509049+00:00
-- url     : https://prove2.me/theorems/cf80af54-40e2-48a2-9a82-41c32cf8ac54
-- title:
--   Block P
-- statement:
--   Definitions and structural lemmas for Block P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/BlockP.lean

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Theorems.hex_58.hex_47.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_blk_strictMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem bp_filter_eq_map {n : ℕ} (ε : Fin n → Bool) (b : Bool) :
    (univ.filter fun i : Fin n => ε i = b) =
      univ.map ((univ.filter fun i : Fin n => ε i = b).orderEmbOfFin rfl).toEmbedding := by
  exact (Finset.map_orderEmbOfFin_univ _ rfl).symm
theorem bp_blk_surj {n : ℕ} (ε : Fin n → Bool) (b : Bool) (i : Fin n) (h : ε i = b) :
    ∃ r, blk ε b r = i := by
  have hi : i ∈ univ.filter fun i : Fin n => ε i = b := by simp [h]
  rw [bp_filter_eq_map] at hi
  obtain ⟨r, _, hr⟩ := Finset.mem_map.mp hi
  exact ⟨r, hr⟩
theorem bp_blk_disj {n : ℕ} (ε : Fin n → Bool) (r : Fin (cnt ε true)) (s : Fin (cnt ε false)) :
    blk ε true r ≠ blk ε false s := by
  intro h
  have h1 : ε (blk ε true r) = true := by
    have := Finset.orderEmbOfFin_mem (univ.filter fun i : Fin n => ε i = true) rfl r
    simpa [blk] using this
  have h2 : ε (blk ε false s) = false := by
    have := Finset.orderEmbOfFin_mem (univ.filter fun i : Fin n => ε i = false) rfl s
    simpa [blk] using this
  rw [h, h2] at h1
  exact Bool.false_ne_true h1
def bp_e {n : ℕ} (ε : Fin n → Bool) : Fin (cnt ε true) ⊕ Fin (cnt ε false) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (blk ε true) (blk ε false)) (by
    constructor
    · rintro (r | r) (s | s) h
      · exact congrArg Sum.inl ((blk_strictMono ε true).injective h)
      · exact absurd h (bp_blk_disj ε r s)
      · exact absurd h.symm (bp_blk_disj ε s r)
      · exact congrArg Sum.inr ((blk_strictMono ε false).injective h)
    · intro i
      cases hb : ε i
      · obtain ⟨r, hr⟩ := bp_blk_surj ε false i hb
        exact ⟨Sum.inr r, hr⟩
      · obtain ⟨r, hr⟩ := bp_blk_surj ε true i hb
        exact ⟨Sum.inl r, hr⟩)
end ReciprocityTheory.ChartRestriction.TR.Weyl


