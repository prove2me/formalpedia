-- Prove2me | solution 1 for SquareMaximality.Dual.simpleEdgeLabeledGraph_reducedLaplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:14.199616+00:00
-- url     : https://prove2.me/submissions/16712e7b-ea5a-4c9b-8852-ab8e95b7f479

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_73.hex_11.Thm_SquareMaximality_Dual_simpleEdgeLabeledGraph_laplacian

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    (simpleEdgeLabeledGraph G).reducedLaplacian ℤ root =
      reducedLapMatrix G root := by
  ext u v
  exact congr_fun (congr_fun (simpleEdgeLabeledGraph_laplacian G) u.1) v.1
end SquareMaximality.Dual
