-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:10.179705+00:00
-- url     : https://prove2.me/submissions/5d516898-9ed1-4b4c-93a4-d0843bd47d04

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
theorem solution [Finite E] (u v : V) :
    G.adjacencyMatrix u v = G.adjacencyMultiplicity u v := by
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
  | (try unfold G.adjacencyMatrix; try unfold G.adjacencyMultiplicity; first | rfl | simp_all | ring | omega | grind | aesop)
