-- Prove2me | Definitions.hex_04.hex_9e.Def_Tile_Construction_Passes_Cbp_InstalledClosure
-- name    : Tile_Construction_Passes_Cbp_InstalledClosure
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:38:18.926714+00:00
-- url     : https://prove2.me/theorems/049e5f06-0cf5-5900-b9be-3ab26451d0ab
-- title:
--   Tile.Construction.Passes.Cbp.InstalledClosure
-- statement:
--   # Certified SELECT scans on either parity -/.
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.InstalledClosure` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/InstalledClosure.lean

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
import Definitions.hex_88.hex_3d.Def_Tile_Construction_Select_BF1oSelect_part2
import Definitions.hex_c7.hex_38.Def_Tile_Construction_Select_BF0oSelect
import Definitions.hex_6c.hex_3e.Def_Tile_Construction_Select_BF2oSelect_part2
import Definitions.hex_3a.hex_6d.Def_Tile_Construction_Select_BF3oSelect_part2

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledClosure

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Passes.Cbp.Residue

/-- C5 exclusion on the installed arrays: an actual named TAKE edge reachable
from an installed header forces that header to be H.sel. -/
def NonSelectTakeFree : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header) (state next : Nat)
    (read written : Bool),
    InstalledCbp.Reach side odd header state → InstalledCbp.Edge side odd state read written next →
    Tile.Construction.Select.PrefixEffect.namedTakeB state read written
        next = true → header = .select

/-- C5 existence on the installed arrays: each semantic pair occurs at an
actual named edge reachable from H.sel. -/
def SelectTakesReachable : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (source target : InstalledCbp.Name),
    Tile.Construction.Take.Prime.SemTake source target →
        InstalledCbp.ReachableTake side odd .select source target

/-- C6 inclusion on the installed arrays: every actual E post of the
residue-one set of H.sel is a named E state. -/
def ResiduePostAbsorbed : Prop :=
  ∀ (side : Fin 4) (odd : Bool) (finish : Nat), EPost side odd finish → InstalledCbp.EState finish

/-- The existing SELECT certificate at each odd installed table. -/
def oddTable : Fin 4 → BFSelectTable
  | 0 => BF0o.selTable
  | 1 => BF1o.selTable
  | 2 => BF2o.selTable
  | 3 => BF3o.selTable

/-- The certificate of a parity. -/
def parityTable (side : Fin 4) : Bool → BFSelectTable
  | false => evenTable side
  | true => oddTable side

end Tile.Construction.Passes.Cbp.InstalledClosure


