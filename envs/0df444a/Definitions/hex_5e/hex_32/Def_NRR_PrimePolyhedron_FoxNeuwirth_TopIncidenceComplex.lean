-- Prove2me | Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:40:47.751462+00:00
-- url     : https://prove2.me/theorems/5e32329f-31e6-53b8-93d6-0b4f0f3cc2a4
-- title:
--   Top Incidence Complex
-- statement:
--   Definitions and structural lemmas for Top Incidence Complex, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean

import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Theorems.hex_da.hex_fc.Thm_NRR_FoxNeuwirth_actualTopBoundaryCoefficient_eq_zero_prime
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace NRR
open scoped BigOperators
variable {p : Nat}
variable {R : Type*} [CommRing R]
namespace FoxNeuwirth
abbrev TopCellChain (p : Nat) (R : Type*) :=
  BarredPermutation.TopCell p → R
abbrev FacetChain (p : Nat) (R : Type*) :=
  BarredPermutation p → R
noncomputable def topIncidenceBoundary
    (chain : TopCellChain p R) : FacetChain p R :=
  fun a => ∑ c : BarredPermutation.TopCell p,
    (signedIncidence a (c : BarredPermutation p) : R) * chain c
def zeroFacetBoundary
    (_chain : FacetChain p R) : PUnit.{0} → R :=
  fun _ => 0
theorem zeroFacetBoundary_comp_topIncidenceBoundary
    (chain : TopCellChain p R) :
    zeroFacetBoundary (topIncidenceBoundary chain) = (fun _ => (0 : R)) := by
  funext u
  rfl
noncomputable def orientedTopChain
    (hp : Nat.Prime p) : TopCellChain p (ZMod p) :=
  fun c => orientedTopCoefficient (c : BarredPermutation p)
theorem topIncidenceBoundary_orientedTopChain_eq_zero
    (hp : Nat.Prime p) :
    topIncidenceBoundary (orientedTopChain hp) = 0 := by
  funext a
  exact actualTopBoundaryCoefficient_eq_zero_prime hp a
structure PrimeTopIncidenceData (hp : Nat.Prime p) where
  topChain : TopCellChain p (ZMod p)
  topChain_eq : topChain = orientedTopChain hp
  boundary_zero : topIncidenceBoundary topChain = 0
  boundary_squared : zeroFacetBoundary (topIncidenceBoundary topChain) =
    (fun _ => (0 : ZMod p))
noncomputable def primeTopIncidenceData
    (hp : Nat.Prime p) : PrimeTopIncidenceData hp where
  topChain := orientedTopChain hp
  topChain_eq := rfl
  boundary_zero := topIncidenceBoundary_orientedTopChain_eq_zero hp
  boundary_squared := zeroFacetBoundary_comp_topIncidenceBoundary _
noncomputable def primeTopIncidenceFiniteCycle
    (hp : Nat.Prime p) : FiniteIncidenceCycle (ZMod p) :=
  primeActualFiniteIncidenceCycle hp
end FoxNeuwirth
end NRR


