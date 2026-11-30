-- Prove2me | Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
-- name    : Scott1980_Neighborhood_Theorem88n
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:21:15.644168+00:00
-- url     : https://prove2.me/theorems/edfda75d-54c0-51f1-b859-3c7842437779
-- title:
--   Theorem88n
-- statement:
--   Definitions and structural lemmas for Theorem88n, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
noncomputable def isoInj : ApproximableMap D (DprimeUCode P) := ofIso (domainIsoCode P)
noncomputable def isoProj : ApproximableMap (DprimeUCode P) D := ofIso (domainIsoCode P).symm
end Scott1980.Neighborhood


