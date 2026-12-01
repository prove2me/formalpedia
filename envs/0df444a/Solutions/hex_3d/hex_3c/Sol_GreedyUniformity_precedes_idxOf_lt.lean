-- Prove2me | solution 1 for GreedyUniformity.precedes_idxOf_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:50.393915+00:00
-- url     : https://prove2.me/submissions/5acf2d0b-2032-4aa2-8a49-976a9e31bd6d

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution {l : List V} {u v : V}
    (hl : l.Nodup) (h : Precedes l u v) :
    l.idxOf u < l.idxOf v := by
  rcases h with ⟨a, b, c, rfl⟩
  let p : List V := a ++ u :: b
  have hnd : (p ++ v :: c).Nodup := by
    simpa [p, List.append_assoc] using hl
  have hu : u ∈ p := by
    simp [p]
  have hd : List.Disjoint p (v :: c) :=
    (List.nodup_append'.1 hnd).2.2
  have hvnot : v ∉ p := by
    intro hv
    have hne := (List.disjoint_iff_ne.mp hd) v hv v (by simp)
    exact hne rfl
  change (p ++ v :: c).idxOf u < (p ++ v :: c).idxOf v
  rw [List.idxOf_append_of_mem hu, List.idxOf_append_of_notMem hvnot]
  simpa using List.idxOf_lt_length_iff.mpr hu
end GreedyUniformity
