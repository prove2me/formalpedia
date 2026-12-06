-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_al
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:13:24.363568+00:00
-- url     : https://prove2.me/submissions/6f053a2e-b920-49d4-a34d-ecccf8b19711

import Definitions.hex_b3.hex_54.Def_Tile_Construction_Passes_Cbp_ClosureCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Cbp.ClosureCheck
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.ClosureCheck

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

theorem takeFree_al_0e : takeFreeCheck (cbpData 0 false) 0 = true := by decide +kernel

theorem takeFree_al_0o : takeFreeCheck (cbpData 0 true) 0 = true := by decide +kernel

theorem takeFree_al_1e : takeFreeCheck (cbpData 1 false) 0 = true := by decide +kernel

theorem takeFree_al_1o : takeFreeCheck (cbpData 1 true) 0 = true := by decide +kernel

theorem takeFree_al_2e : takeFreeCheck (cbpData 2 false) 0 = true := by decide +kernel

theorem takeFree_al_2o : takeFreeCheck (cbpData 2 true) 0 = true := by decide +kernel

theorem takeFree_al_3e : takeFreeCheck (cbpData 3 false) 0 = true := by decide +kernel

theorem takeFree_al_3o : takeFreeCheck (cbpData 3 true) 0 = true := by decide +kernel

theorem takeFree_al_proof (side : Fin 4) (odd : Bool) : takeFreeCheck (cbpData side odd) 0 = true :=
  by fin_cases side <;> cases odd
     exacts [takeFree_al_0e, takeFree_al_0o, takeFree_al_1e, takeFree_al_1o, takeFree_al_2e,
         takeFree_al_2o, takeFree_al_3e, takeFree_al_3o]

end Tile.Construction.Passes.Cbp.ClosureCheck



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.ClosureCheck in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData) in
open Tile.Construction.Platform.StaticContracts in
theorem solution :
    ∀ (side : Fin 4) (odd : Bool),
    takeFreeCheck (cbpData side odd) 0 = true :=
  @Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_al_proof
end
