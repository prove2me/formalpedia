-- Prove2me | solution 1 for NRR.PowerDiagram.cell_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:18:25.690158+00:00
-- url     : https://prove2.me/submissions/94345e9c-1b02-4a98-9239-7b4cb2db127b

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_08.hex_ae.Thm_NRR_Halfspace_convex
import Theorems.hex_1a.hex_31.Thm_NRR_PowerDiagram_cell_eq_iInter_halfspace


set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    Convex ℝ (cell s w i) := by
  rw [cell_eq_iInter_halfspace]
  exact convex_iInter (fun j => NRR.Halfspace.convex _ _)
end NRR.PowerDiagram
