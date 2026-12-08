-- Prove2me | solution 2 for Scott1980.Neighborhood.PFmap_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:57:36.840481+00:00
-- url     : https://prove2.me/submissions/43f0fb1a-b3b7-46e3-bef7-631af125f329

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}
theorem solution {f : ApproximableMap V W} {A : Set (Set α)} {B : Set (Set β)} :
    (PFmap f).rel A B ↔ V.PDmem A ∧ W.PDmem B ∧ ∀ X ∈ A, ∃ Y ∈ B, f.rel X Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
