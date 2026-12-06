-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF.out_scan3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:31:48.756896+00:00
-- url     : https://prove2.me/submissions/29b8efc6-8f2b-4f81-bd1f-56ef42c161ee

import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Init.Core
import Init.Data.List.Basic
import Init.Prelude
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF0eOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem out_scan3_proof : (((outCodeOf outCode).drop (3 * 64)).take 64).all
    (rowCheckF (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (Tile.Construction.Select.TraceTable.recTree data) outKeyCode
      (codeTree (outCodeOf outCode))) = true := by
  decide +kernel

end Tile.Construction.Select.Select.BF



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    (((outCodeOf outCode).drop (3 * 64)).take 64).all
    (rowCheckF (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (Tile.Construction.Select.TraceTable.recTree data) outKeyCode
      (codeTree (outCodeOf outCode))) = true :=
  @Tile.Construction.Select.Select.BF.out_scan3_proof
end
