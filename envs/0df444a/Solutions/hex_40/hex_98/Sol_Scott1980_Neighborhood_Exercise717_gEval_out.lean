-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise717.gEval_out
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:13.596972+00:00
-- url     : https://prove2.me/submissions/28ab03cd-78ff-4cff-a5b0-c2c0bd1dff8e

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_e8.hex_6f.Thm_Scott1980_Neighborhood_Exercise717_gStep_gamma
import Theorems.hex_af.hex_b7.Thm_Scott1980_Neighborhood_Exercise717_gStep_leaf
import Theorems.hex_cd.hex_d4.Thm_Scott1980_Neighborhood_Exercise717_gStep_node
import Theorems.hex_1d.hex_a7.Thm_Scott1980_Neighborhood_Exercise717_gEval_pair
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
variable (fe fU fV : ℕ → ℕ) (mIdx : ℕ)
namespace Scott1980.Neighborhood.Exercise717
theorem _root_.solution (n cert : ℕ) :
    (gEval fe fU fV mIdx (Nat.pair n cert)).unpair.2 = cert.unpair.1 := by
  rw [gEval_pair]
  rcases nat_shape n with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [gStep_gamma, unpair_pair_snd]
  · rw [gStep_leaf, unpair_pair_snd]
  · rw [gStep_node, unpair_pair_snd]
end Scott1980.Neighborhood.Exercise717
