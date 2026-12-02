-- Prove2me | solution 1 for SquareMaximality.Dual.InjectiveGraphHom.objective_le_pullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:46.996276+00:00
-- url     : https://prove2.me/submissions/2ae973c9-2acf-4f69-8346-2f1656be306e

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_7f.hex_0f.Thm_SquareMaximality_Dual_InjectiveGraphHom_dirichletEnergy_pullback_le

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
namespace InjectiveGraphHom
theorem _root_.solution
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : InjectiveGraphHom G H) (a b : V) (f : W → ℝ) :
    dirichletObjective H (e.toEmbedding a) (e.toEmbedding b) f ≤
      dirichletObjective G a b (e.pullback f) := by
  unfold dirichletObjective InjectiveGraphHom.pullback
  have henergy := e.dirichletEnergy_pullback_le f
  change dirichletEnergy G (fun v ↦ f (e.toEmbedding v)) ≤
    dirichletEnergy H f at henergy
  linarith
end InjectiveGraphHom
end SquareMaximality.Dual
