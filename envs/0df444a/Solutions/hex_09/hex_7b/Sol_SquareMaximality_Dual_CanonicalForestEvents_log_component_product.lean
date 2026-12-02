-- Prove2me | solution 1 for SquareMaximality.Dual.CanonicalForestEvents.log_component_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:38:12.633338+00:00
-- url     : https://prove2.me/submissions/d3d8439e-6cd5-496f-87ac-31ea79189962

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Theorems.hex_2f.hex_81.Thm_SquareMaximality_Dual_CanonicalForestEvents_ratio_component_product
import Theorems.hex_e0.hex_9e.Thm_SquareMaximality_Dual_CanonicalForestEvents_boundaryTau_pos
import Theorems.hex_3b.hex_e5.Thm_SquareMaximality_Dual_CanonicalForestEvents_interiorTau_pos
import Theorems.hex_c0.hex_4e.Thm_SquareMaximality_Boundary_log_component_product_of_ratio
import Theorems.hex_94.hex_3c.Thm_SquareMaximality_tauRect_pos
import Theorems.hex_43.hex_ea.Thm_SquareMaximality_tau_pos_iff_connected


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}
namespace SquareMaximality.Dual.CanonicalForestEvents
theorem _root_.solution
    (d : CanonicalForestEvents A R S)
    (hconn : (inducedGrid A).Connected)
    (hneg : (rectangleDual (R + 1) (S + 1)).ForestBlockNegativeCorrelation) :
    Real.log (tau A : ℝ) - Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
      (Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ)) +
      ∑ i, (Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalInterior R S A i) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ)) := by
  apply Boundary.log_component_product_of_ratio
  · exact (tau_pos_iff_connected A).mpr hconn
  · exact tauRect_pos (by omega) (by omega)
  · exact d.boundaryTau_pos
  · exact d.interiorTau_pos
  · exact d.ratio_component_product hneg
end SquareMaximality.Dual.CanonicalForestEvents
