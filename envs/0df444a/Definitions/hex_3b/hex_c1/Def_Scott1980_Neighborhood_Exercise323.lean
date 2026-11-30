-- Prove2me | Definitions.hex_3b.hex_c1.Def_Scott1980_Neighborhood_Exercise323
-- name    : Scott1980_Neighborhood_Exercise323
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:54:02.43923+00:00
-- url     : https://prove2.me/theorems/3bc13ad9-e55d-5592-b8d7-093b73998cd7
-- title:
--   Exercise323
-- statement:
--   Definitions and structural lemmas for Exercise323, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise323.lean

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} (V : NeighborhoodSystem α)
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
instance : Subsingleton (ApproximableMap V unitSys) :=
  ⟨fun _ _ => ext_of_toElementMap fun _ => Subsingleton.elim _ _⟩
instance : Unique (ApproximableMap V unitSys) where
  default := constMap V (default : unitSys.Element)
  uniq _ := Subsingleton.elim _ _
def toUnit : ApproximableMap V unitSys := default
def homAdjunction (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β)
    (V₂ : NeighborhoodSystem γ) :
    ApproximableMap (prod V₀ V₁) V₂ ≃o ApproximableMap V₀ (funSpace V₁ V₂) :=
  curryEquiv V₀ V₁ V₂
end Scott1980.Neighborhood


