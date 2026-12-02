-- Prove2me | Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
-- name    : SquareMaximality_Boundary_Completion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:18:58.872771+00:00
-- url     : https://prove2.me/theorems/cc42d81e-be3a-53a9-b7aa-c9beeba73852
-- title:
--   Completion
-- statement:
--   Definitions and structural lemmas for Completion, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Completion.lean

import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
structure ManuscriptHullInputs (κ : ℝ) : Type where
  forestEvents : ∀ {A : Finset Point} {R S : ℕ},
    (inducedGrid A).Connected → IsRectHull A 0 0 (R + 1) (S + 1) →
      Dual.CanonicalForestEvents A R S
  boundaryPlanarTreeComplement : ∀ {A : Finset Point} {R S : ℕ},
    (inducedGrid A).Connected → IsRectHull A 0 0 (R + 1) (S + 1) →
      Dual.BoundaryPlanarTreeComplement R S A
  halfPlaneTwoForestResistance : Dual.HalfPlaneTwoForestResistanceBound κ
  interiorPlanarDuality : ∀ {A : Finset Point} {R S : ℕ},
    (inducedGrid A).Connected → IsRectHull A 0 0 (R + 1) (S + 1) →
      ∀ i, Dual.InteriorPlanarDualityInput A R S i
namespace ManuscriptHullInputs
variable {κ : ℝ}
end ManuscriptHullInputs
end Boundary
end SquareMaximality


