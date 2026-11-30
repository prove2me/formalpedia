-- Prove2me | solution 1 for Montgomery.image_part_eq_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:59:58.546277+00:00
-- url     : https://prove2.me/submissions/cf4081dc-3aa9-4d41-a3af-2770f3f97243

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Theorems.hex_d1.hex_c9.Thm_Montgomery_injOn_part_of_isClique

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) {K : Finset V}
    (hK : K ∈ G.cliqueFinset r) : K.image part = univ := by
  rw [SimpleGraph.mem_cliqueFinset_iff] at hK
  apply eq_univ_of_card
  rw [card_image_of_injOn (injOn_part_of_isClique hG hK.1), hK.2, Fintype.card_fin]
end Montgomery
