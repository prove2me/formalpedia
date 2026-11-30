-- Prove2me | Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
-- name    : Scott1980_Neighborhood_Exercise416
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:38:30.889889+00:00
-- url     : https://prove2.me/theorems/8db74118-7954-4339-8e2e-22fc8a02fd1f
-- title:
--   Exercise416
-- statement:
--   Definitions and structural lemmas for Exercise416, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Theorems.hex_e0.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sInf
import Theorems.hex_57.hex_c3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sInf_le

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
namespace NeighborhoodSystem
theorem f_sInf_le (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) : f (V.sInf S hS) ≤ V.sInf S hS := by
  apply V.le_sInf
  intro s hsS
  calc f (V.sInf S hS) ≤ f s := hf (V.sInf_le S hS hsS)
    _ = s := hfix s hsS
def optimalFix (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element) (hS : S.Nonempty)
    (hfix : ∀ s ∈ S, f s = s) : V.Element :=
  monoFix f (f_sInf_le f hf S hS hfix)
end NeighborhoodSystem
end Scott1980.Neighborhood


