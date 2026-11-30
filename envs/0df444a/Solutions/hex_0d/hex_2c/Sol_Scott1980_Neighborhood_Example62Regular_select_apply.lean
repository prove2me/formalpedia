-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.select_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:04:50.982686+00:00
-- url     : https://prove2.me/submissions/87b8afdd-4db8-43e3-bc0a-b39d9cd769ba

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (a : Tree n) (σ τ : List (Fin n)) : select a σ τ = a (σ ++ τ) := rfl
end Scott1980.Neighborhood.Example62Regular
