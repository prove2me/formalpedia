-- Prove2me | Definitions.hex_8b.hex_64.Def_SscGroupTrace
-- name    : SscGroupTrace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:01.640875+00:00
-- url     : https://prove2.me/theorems/8b640df4-eabd-5eba-b7e3-fad050215a1c
-- title:
--   Traversal of one group product
-- statement:
--   Account for the sixty-four suspended calls and the multiplication of their returned values.

import Definitions.hex_ed.hex_a3.Def_SscNodeCommands
import Definitions.hex_90.hex_ec.Def_SscNodeMoves

namespace Ssc.D1.GroupTrace

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves

def partialProduct (op : Word→Word→Word) (child : Fin 64→Word) (seed : Word) (g : ℕ) :=
  (List.range g).foldl (fun word (i : ℕ)=>op word (child (Fin.ofNat 64 i))) seed

theorem start (op f seed) : partialProduct op f seed 0=seed := rfl

theorem succ (op f seed g) : partialProduct op f seed (g+1)=op (partialProduct op f seed g) (f (Fin.ofNat 64 g)) := by
  simp only [partialProduct,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem all_ (op f seed) : partialProduct op f seed 64=(List.finRange 64).foldl (fun w i=>op w (f i)) seed := by
  rw [partialProduct,show List.range 64=(List.finRange 64).map Fin.val by simp,List.foldl_map]
  simp

set_option maxRecDepth 7000
set_option maxHeartbeats 550000

variable (alu : BinaryMagnitude.Sound) (x : Parameters) (B : ℕ) (native : Word→Word→Prop)
    (N : Node) (t j : ℕ) (rows pairs total q xs init trail : Word) (answer : Fin 64→Word)
    (K : ℕ)

theorem loop
    (fits : ∀g≤64,(state (groups N t j rows pairs total q xs g (partialProduct (multiply x N t) answer init g)) trail).length≤B)
    (children : ∀g : Fin 64,
      let product := partialProduct (multiply x N t) answer init g.val
      let saved := framed (packed (groups N t j rows pairs total q xs (g.val+1) product)) trail
      path alu x B native (state (initial (child x N t j g.val xs)) saved) (returned x (answer g) saved) K) :
    path alu x B native (state (groups N t j rows pairs total q xs 0 init) trail)
      (state (modes N t j rows pairs (accumulate x N t total (partialProduct (multiply x N t) answer init 64)) q) trail)
      (64*(1+K)+1) := by
  let product := partialProduct (multiply x N t) answer init
  let atGroup := fun g=>state (groups N t j rows pairs total q xs g (product g)) trail
  have one (i : ℕ) (hi : i<64) : path alu x B native (atGroup i) (atGroup (i+1)) (1+K) := by
    let g : Fin 64 := ⟨i,hi⟩
    let parent := groups N t j rows pairs total q xs (i+1) (product i)
    let stack := framed (packed parent) trail
    have call := @NodeMoves.descend alu x B native _ _ _ trail (fits i hi.le)
      (NodeCommands.descend alu x N t j i rows pairs total q xs (product i) hi)
    have ret := children g
    change path alu x B native (state (initial (child x N t j i xs)) stack) (returned x (answer g) stack) K at ret
    have value : returned x (answer g) stack=atGroup (i+1) := by
      change returned x (answer g) (framed (packed parent) trail)=_
      rw [back,show NodeLoop.resume.value ![packed x.fields,packed parent,answer g]=
        packed (groups N t j rows pairs total q xs (i+1) (multiply x N t (product i) (answer g))) from NodeCommands.resumed ..]
      have cast : (Fin.ofNat 64 i)=g := Fin.ext (Nat.mod_eq_of_lt hi)
      change state (groups N t j rows pairs total q xs (i+1) _) trail=state (groups N t j rows pairs total q xs (i+1) _) trail
      rw [show product (i+1)=multiply x N t (product i) (answer (Fin.ofNat 64 i)) from succ ..,cast]
    rw [value] at ret
    exact chain call ret
  have travel := iterate (alu:=alu) (x:=x) (B:=B) (native:=native) atGroup 64 (1+K) one
  have finish := @NodeMoves.again alu x B native _ _ trail (fits 64 le_rfl)
    (NodeCommands.sumMode alu x N t j 64 rows pairs total q xs (product 64) le_rfl)
  exact chain travel finish

end Ssc.D1.GroupTrace


