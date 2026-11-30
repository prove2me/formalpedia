-- Prove2me | solution 1 for Montgomery.restrF_liftF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:19:05.49549+00:00
-- url     : https://prove2.me/submissions/7a6dcbac-a381-4b54-b8dd-8e7e5dd3a32f

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF
public import Theorems.hex_ce.hex_7b.Thm_Montgomery_mem_restrF

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}
namespace Montgomery
theorem _root_.solution (T : Finset {x // x ∈ U}) : restrF U (liftF U T) = T := by
  ext a
  rw [mem_restrF, mem_liftF]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨a.2, h⟩
end Montgomery
