-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1o.sel_headerCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:25:02.750938+00:00
-- url     : https://prove2.me/submissions/9331e293-6cd3-412b-8336-cabd6449dcd9

import Definitions.hex_f1.hex_6b.Def_Tile_Construction_Select_BF1oInstance
import Definitions.hex_2f.hex_57.Def_Tile_Construction_Select_SelectTransfer
import Definitions.hex_c2.hex_03.Def_Tile_Construction_Select_PhysicalCarriedWord_part2
import Definitions.hex_f0.hex_6c.Def_Tile_Construction_Select_BF1oSelect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.List.Basic
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1o.keyTable = BF0o.keyTable := id rfl

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF1oInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1o machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1o.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1o.keyALIGN, BF1o.keyFUP, BF1o.keyPACE, BF1o.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF1oSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem sel_headerCheck_proof : data.selHeaderCheckB selCodeS selStart = true :=
  tables_agree.selHeaderCheckB (by decide) BF.sel_headerCheck

end Tile.Construction.Select.Select.BF1o



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1o in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Encoding.SelectionAutomaton (Act) in
theorem solution :
    data.selHeaderCheckB selCodeS selStart = true :=
  @Tile.Construction.Select.Select.BF1o.sel_headerCheck_proof
end
