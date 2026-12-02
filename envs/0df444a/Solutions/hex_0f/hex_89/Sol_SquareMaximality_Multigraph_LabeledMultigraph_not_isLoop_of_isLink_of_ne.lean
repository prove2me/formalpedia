-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.not_isLoop_of_isLink_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:17.00645+00:00
-- url     : https://prove2.me/submissions/b8a2f97e-e52a-4487-a70c-93139312beab

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (h : G.IsLink e u v) (hne : u ≠ v) : ¬G.IsLoop e := by
  change G.ends e = s(u, v) at h
  change ¬(G.ends e).IsDiag
  rw [h, Sym2.mk_isDiag_iff]
  exact hne
end SquareMaximality.Multigraph.LabeledMultigraph
