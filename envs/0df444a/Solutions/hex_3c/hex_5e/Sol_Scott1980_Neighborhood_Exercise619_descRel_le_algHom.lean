-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.descRel_le_algHom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:54.17385+00:00
-- url     : https://prove2.me/submissions/a47063c4-1c3b-43a4-9032-1eaed2f5d9bd

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
import Theorems.hex_6a.hex_60.Thm_Scott1980_Neighborhood_Exercise619_algHom_fix
import Theorems.hex_86.hex_bf.Thm_Scott1980_Neighborhood_Exercise619_FExpr_map_mono
import Theorems.hex_1f.hex_02.Thm_Scott1980_Neighborhood_Exercise619_GExpr_map_mono


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {N : ScottSys} (hN : ([] : Str) ∈ N.sys.master) (B : TAlgebra (TexpF N))
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (g : AlgHom (ExpAlg N hN) B) : ∀ n, descRel hN B n ≤ g.hom.1
  | 0 => constBot_le _
  | n + 1 => by
      rw [descRel_succ, algHom_fix hN B g]
      exact comp_mono_gen le_rfl
        (comp_mono_gen ((Texp N).map_mono (solution g n)) le_rfl)
end Scott1980.Neighborhood.Exercise619
