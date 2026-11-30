-- Prove2me | Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T14:36:13.637136+00:00
-- url     : https://prove2.me/theorems/65e337e1-8216-54a3-bac7-d2bbe6ca4a63
-- title:
--   Barycentric Subdivision Homotopy Formula
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Homotopy Formula, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
noncomputable def homotopyBoundaryTerm (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (c : singularChainGroup R X n) : singularChainGroup R X n :=
  match n with
  | 0 => 0
  | m + 1 => (barycentricSubdivisionHomotopyLinearMap R X m).hom
      ((singularBoundary R X m).hom c)
end AffineBarycentricSubdivision
end SphereOddDegree


