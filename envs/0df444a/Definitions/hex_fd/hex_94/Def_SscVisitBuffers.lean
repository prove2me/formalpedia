-- Prove2me | Definitions.hex_fd.hex_94.Def_SscVisitBuffers
-- name    : SscVisitBuffers
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:05.019736+00:00
-- url     : https://prove2.me/theorems/fd94ee26-393c-54eb-bd26-ff5ebf6c0dcd
-- title:
--   Live buffers during a sample
-- statement:
--   Verify the storage for all intermediate sums, products and enumeration frontiers in a node.

import Definitions.hex_58.hex_3a.Def_SscFrameUsage

namespace Ssc.D1.GridSpace

open WordCode WordFunction NodeStore NodeFrame

structure Buffers (x : Parameters) (N : Node) (val : ℕ→ℕ→Word) (R : ℕ) : Prop where
  node : FrameUsage.NodeFits R N
  dims : Dimensions x N val R

namespace Buffers

variable {x N val R} (F : Buffers x N val R)
include F

theorem row {t : ℕ} (h : t≤2*half x N) :
    (packed (NodeFrame.row N t (GridTrace.rows x N val t))).length≤FrameCapacity.frame (capacity R) :=
  FrameUsage.fields F.node 1 t 0 _ [] [] [] [] 0 [] (by decide) (h.trans F.dims.shifts) (Nat.zero_le _)
    (rows x N val R F.dims h) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by decide) (Nat.zero_le _)

theorem sample {t j : ℕ} (ht : t<2*half x N) (hj : j≤x.points) :
    (packed (NodeFrame.sample N t j (GridTrace.rows x N val t) (GridTrace.pairs x N val t j))).length≤FrameCapacity.frame (capacity R) :=
  FrameUsage.fields F.node 2 t j _ _ [] [] [] 0 [] (by decide) (ht.le.trans F.dims.shifts) (hj.trans F.dims.points)
    (rows x N val R F.dims ht.le) (pairs x N val R F.dims ht hj) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by decide) (Nat.zero_le _)

theorem modes {t j : ℕ} (ht : t<2*half x N) (hj : j≤x.points) {sum q : Word} (size : sum.length≤block R)
    (pos : 0<v x N t) (coord : count x N t≤R) (room : q.length≤PointFold.frontierRoom x N t) :
    (packed (NodeFrame.modes N t j (GridTrace.rows x N val t) (GridTrace.pairs x N val t j) sum q)).length≤FrameCapacity.frame (capacity R) :=
  FrameUsage.fields F.node 3 t j _ _ sum q [] 0 [] (by decide) (ht.le.trans F.dims.shifts) (hj.trans F.dims.points)
    (rows x N val R F.dims ht.le) (pairs x N val R F.dims ht hj) size (room.trans (frontier pos (F.dims.precision _ ht) coord))
    (Nat.zero_le _) (by decide) (Nat.zero_le _)

theorem groups {t j : ℕ} (ht : t<2*half x N) (hj : j≤x.points) {sum q prod : Word} {xs : List ℕ} {g : ℕ}
    (pos : 0<v x N t) (coord : count x N t≤R) (sumFit : sum.length≤block R) (room : q.length≤PointFold.frontierRoom x N t)
    (chosen : xs∈PointFold.choices x N t) (gg : g≤64) (product : prod.length≤block R) :
    (packed (NodeFrame.groups N t j (GridTrace.rows x N val t) (GridTrace.pairs x N val t j) sum q (ModeCursorTape.nums xs) g prod)).length≤FrameCapacity.frame (capacity R) := by
  have b : PointFold.budget x N t≤R := (Nat.sub_le _ 1).trans (F.dims.precision _ ht)
  have f := PointFold.digitsSmall chosen
  exact FrameUsage.fields F.node 4 t j _ _ sum q _ g prod (by decide) (ht.le.trans F.dims.shifts) (hj.trans F.dims.points)
    (rows x N val R F.dims ht.le) (pairs x N val R F.dims ht hj) sumFit (room.trans (frontier pos (F.dims.precision _ ht) coord))
    (by omega) gg product

end Buffers

end Ssc.D1.GridSpace


