-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.88688+00:00
-- url     : https://prove2.me/submissions/eb60feff-4b08-4dd1-87f7-850e54bbb3d6

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex
theorem solution (R : Type*) [CommRing R] [Fintype V] [Finite E]
    (root : V) (u v : AwayFrom root) :
    G.reducedLaplacian R root u v = G.laplacian R u.1 v.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold G.reducedLaplacian; try unfold root; try unfold G.laplacian; first | rfl | simp_all | ring | omega | grind | aesop)
