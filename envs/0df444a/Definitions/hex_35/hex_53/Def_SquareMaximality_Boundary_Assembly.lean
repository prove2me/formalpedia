-- Prove2me | Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
-- name    : SquareMaximality_Boundary_Assembly
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:15:11.41733+00:00
-- url     : https://prove2.me/theorems/35537e7d-05f8-5cd6-8365-c56ff51386fb
-- title:
--   Assembly
-- statement:
--   Definitions and structural lemmas for Assembly, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
structure HullFactorData (κ : ℝ) (S : Finset Point) (r s : ℕ) where
  componentCount : ℕ
  boundary : Finset Point
  interior : Fin componentCount → Finset Point
  partition :
    rectangle 0 0 r s \ S =
      boundary ∪ Finset.univ.biUnion interior
  boundary_disjoint :
    Disjoint boundary (Finset.univ.biUnion interior)
  interior_pairwise :
    ((Finset.univ : Finset (Fin componentCount)) : Set (Fin componentCount)).PairwiseDisjoint
      interior
  componentProduct :
    Real.log (tau S : ℝ) - Real.log (tauRect r s : ℝ) ≤
      (Real.log (tau (rectangle 0 0 r s \ boundary) : ℝ) -
        Real.log (tauRect r s : ℝ)) +
      ∑ i, (Real.log (tau (rectangle 0 0 r s \ interior i) : ℝ) -
        Real.log (tauRect r s : ℝ))
  boundaryFactor :
    Real.log (tau (rectangle 0 0 r s \ boundary) : ℝ) -
        Real.log (tauRect r s : ℝ) ≤
      -κ * (boundary.card : ℝ)
  interiorFactor : ∀ i,
    Real.log (tau (rectangle 0 0 r s \ interior i) : ℝ) -
        Real.log (tauRect r s : ℝ) ≤
      -κ * ((interior i).card : ℝ)
namespace HullFactorData
variable {κ : ℝ} {S : Finset Point} {r s : ℕ}
end HullFactorData
def ComponentwiseHullInputs (κ : ℝ) : Prop :=
  ∀ ⦃S : Finset Point⦄ ⦃r s : ℕ⦄,
    (inducedGrid S).Connected → IsRectHull S 0 0 r s →
    2 ≤ r → 2 ≤ s → Nonempty (HullFactorData κ S r s)
end Boundary
end SquareMaximality


