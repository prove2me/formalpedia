-- Prove2me | Definitions.hex_e3.hex_93.Def_Scott1980_Neighborhood_Exercise214
-- name    : Scott1980_Neighborhood_Exercise214
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T17:33:03.249098+00:00
-- url     : https://prove2.me/theorems/e39388fc-31be-5f3e-98c2-484fcd036186
-- title:
--   Exercise214
-- statement:
--   Definitions and structural lemmas for Exercise214, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Theorems.hex_77.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_exists_principal_eq_apply_principal

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
noncomputable def phi (e : V₀.Element ≃o V₁.Element) {X : Set α} (hX : V₀.mem X) : Set β :=
  Classical.choose (exists_principal_eq_apply_principal e hX)
theorem phi_mem (e : V₀.Element ≃o V₁.Element) {X : Set α} (hX : V₀.mem X) :
    V₁.mem (phi e hX) :=
  Classical.choose (Classical.choose_spec (exists_principal_eq_apply_principal e hX))
end Scott1980.Neighborhood


