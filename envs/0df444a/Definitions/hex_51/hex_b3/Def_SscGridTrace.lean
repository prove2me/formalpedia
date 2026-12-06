-- Prove2me | Definitions.hex_51.hex_b3.Def_SscGridTrace
-- name    : SscGridTrace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:07.404372+00:00
-- url     : https://prove2.me/theorems/51b30d2f-d50d-56df-bb2b-cf941575d2e0
-- title:
--   Traversal of the interpolation grid
-- statement:
--   Visit all shifts and binary points and retain the encoded rows in their numerical order.

import Definitions.hex_b9.hex_03.Def_SscModeTrace

namespace Ssc.D1.GridTrace

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves

def collected (f : ℕ→Word) (n : ℕ) := (List.range n).flatMap f

@[simp] theorem first (f : ℕ→Word) : collected f 0=[] := rfl

theorem succ (f : ℕ→Word) (n : ℕ) : collected f (n+1)=collected f n++f n := by
  simp only [collected,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

variable (x : Parameters) (N : Node) (value : ℕ→ℕ→Word)

def pairs (t j : ℕ) := collected (fun i=>point x N t i++value t i) j
def rows (t : ℕ) := collected (fun i=>framed (framed (natWord (v x N i)) (pairs x N value i x.points)) []) t

theorem pairNext (t j : ℕ) : pairs x N value t (j+1)=pairs x N value t j++(point x N t j++value t j) := succ _ _
theorem rowNext (t : ℕ) : rows x N value (t+1)=rows x N value t++framed (framed (natWord (v x N t)) (pairs x N value t x.points)) [] :=
  succ _ _

theorem grid (alu : BinaryMagnitude.Sound) (B : ℕ) (native : Word→Word→Prop) (trail : Word) (price : ℕ)
    (internal : x.cutoff<M N) (initFits : (state (initial N) trail).length≤B)
    (rowFits : ∀t≤2*half x N,(state (row N t (rows x N value t)) trail).length≤B)
    (pointFits : ∀t<2*half x N,∀j≤x.points,(state (sample N t j (rows x N value t) (pairs x N value t j)) trail).length≤B)
    (pointRun : ∀t<2*half x N,∀j<x.points,
      path alu x B native (state (sample N t j (rows x N value t) (pairs x N value t j)) trail)
        (state (sample N t (j+1) (rows x N value t) (pairs x N value t (j+1))) trail) price) :
    path alu x B native (state (initial N) trail) (returned x (recovery x N (rows x N value (2*half x N))) trail)
      (1+(2*half x N)*(1+x.points*price+1)+1) := by
  let srow := fun t=>state (row N t (rows x N value t)) trail
  have advance (t : ℕ) (ht : t<2*half x N) :
      path alu x B native (srow t) (srow (t+1)) (1+x.points*price+1) := by
    let pt := fun j=>state (sample N t j (rows x N value t) (pairs x N value t j)) trail
    have begin_ := @NodeMoves.again alu x B native _ _ trail (rowFits t ht.le)
      (NodeCommands.beginPoints alu x N t (rows x N value t) ht)
    have middle := iterate (alu:=alu) (x:=x) (B:=B) (native:=native) pt x.points price (pointRun t ht)
    have end_ := @NodeMoves.again alu x B native _ _ trail (pointFits t ht _ le_rfl)
      (NodeCommands.endPoints alu x N t x.points (rows x N value t) (pairs x N value t x.points) le_rfl)
    change path alu x B native (srow t) (state (row N (t+1) (rows x N value (t+1))) trail) _
    rw [rowNext]
    exact chain (chain begin_ middle) end_
  have begin_ := @NodeMoves.again alu x B native _ _ trail initFits (NodeCommands.enterRows alu x N internal)
  have middle := iterate (alu:=alu) (x:=x) (B:=B) (native:=native) srow (2*half x N) (1+x.points*price+1) advance
  have end_ := @NodeMoves.finish alu x B native _ trail _ (rowFits _ le_rfl)
    (NodeCommands.endRows alu x N _ (rows x N value _) le_rfl)
  exact chain (chain begin_ middle) end_

end Ssc.D1.GridTrace


