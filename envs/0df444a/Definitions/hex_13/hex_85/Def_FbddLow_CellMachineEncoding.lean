-- Prove2me | Definitions.hex_13.hex_85.Def_FbddLow_CellMachineEncoding
-- name    : FbddLow_CellMachineEncoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T09:17:42.41339+00:00
-- url     : https://prove2.me/theorems/1385b1a5-e5d1-522b-8bc7-472ea8655dcd
-- title:
--   Serialized three-level Boolean-table lookup
-- statement:
--   A table is a list of planes, each a list of Boolean rows. Three Boolean selectors choose a plane, a row, and a bit. The serialization gates selector flags at each level and inserts default-false sentinels at row and plane boundaries. The bit count is the sum of all row lengths.
-- source:
--   Finite-stack refinement of the memo-cell lookup in the P10 witness-search formalization: https://prove2.me/theorems/b4bcba65-e620-500e-9455-eadbfa0ddee1 . The serialized machine and its input model are specified here; no claim of prior originality is made.

import Definitions.hex_af.hex_5a.Def_FbddLow_BinaryMemo
import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace FbddLow.BitReadTM
abbrev Symbol := Bool × Bool
end FbddLow.BitReadTM

namespace FbddLow.CellReadTM

open FbddLow.BinaryStorage
open FbddLow.BitReadTM

def gate (enabled : Bool) (item : Symbol) : Symbol := (item.1, enabled && item.2)

def taggedChoices {α : Type} (encode : α → List Symbol) : List α → List Bool → List Symbol
  | x :: xs, b :: bs => (encode x).map (gate b) ++ taggedChoices encode xs bs
  | _, _ => []

def rowSymbols (row selector : List Bool) : List Symbol :=
  row.zip selector ++ [(false, true)]

def planeSymbols (plane : List (List Bool)) (k r : List Bool) : List Symbol :=
  taggedChoices (fun row => rowSymbols row r) plane k ++ [(false, true)]

structure Input where
  table : List (List (List Bool))
  nodeSelector : List Bool
  degreeSelector : List Bool
  residueSelector : List Bool

def cellSymbols (input : Input) : List Symbol :=
  taggedChoices (fun plane => planeSymbols plane input.degreeSelector input.residueSelector)
    input.table input.nodeSelector

end FbddLow.CellReadTM

namespace FbddLow.TableSize

def bitCount (table : List (List (List Bool))) : ℕ :=
  (table.map fun plane => (plane.map List.length).sum).sum

end FbddLow.TableSize


