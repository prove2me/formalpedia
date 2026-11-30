-- Prove2me | solution 1 for Montgomery.singleton_mem_cl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:26:34.76379+00:00
-- url     : https://prove2.me/submissions/b6829e38-e252-402a-b1e0-36b1524875f6

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) (z : V) :
    ({z} : Finset V) ∈ cl G part {part z} := by
  rw [mem_cl_iff hG]
  exact ⟨by simp, by simp⟩
end Montgomery
