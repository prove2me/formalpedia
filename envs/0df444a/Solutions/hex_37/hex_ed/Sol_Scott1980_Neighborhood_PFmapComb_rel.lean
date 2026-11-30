-- Prove2me | solution 1 for Scott1980.Neighborhood.PFmapComb_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:30.74373+00:00
-- url     : https://prove2.me/submissions/444afc0d-d474-4428-946a-f98bd280347e

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution {Φ : Set (ApproximableMap V W)}
    {Ψ : Set (ApproximableMap V.PowerDomain W.PowerDomain)} :
    (PFmapComb V W).rel Φ Ψ ↔
      (funSpace V W).mem Φ ∧ (funSpace V.PowerDomain W.PowerDomain).mem Ψ ∧
        ∀ f ∈ Φ, PFmap f ∈ Ψ := Iff.rfl
end Scott1980.Neighborhood
