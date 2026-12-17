-- Prove2me | Definitions.hex_8b.hex_a1.Def_FbddLow_RowMachineEncoding
-- name    : FbddLow_RowMachineEncoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T08:37:07.357878+00:00
-- url     : https://prove2.me/theorems/8ba12b78-ad15-5b7d-b776-b1d56680ab1c
-- title:
--   Serialized plane-selection input and output
-- statement:
--   A plane is a list of Boolean rows. Each row is encoded by a start marker followed by its bits. A table and a Boolean selector are serialized together, with a selector marker before each paired plane. The output encoding tags each selected-plane token. Only paired table entries and selectors are included.
-- source:
--   Finite-stack refinement of the lookup primitive in the P10 witness-search formalization: https://prove2.me/theorems/b4bcba65-e620-500e-9455-eadbfa0ddee1 . The finite-machine statement and its narrower input model are specified here; no claim of prior originality is made.

import Definitions.hex_77.hex_01.Def_FbddLow_BinaryStorage
import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

namespace FbddLow.RowReadTM

abbrev Symbol (τ : Type) := Option τ × Option Bool

def tag {τ : Type} (x : τ) : Symbol τ := (some x, none)

def encodeRows {α τ : Type} (encode : α → List τ) :
    List α → List Bool → List (Symbol τ)
  | row :: rows, b :: selectors =>
      (none, some b) :: ((encode row).map tag ++ encodeRows encode rows selectors)
  | _, _ => []

end FbddLow.RowReadTM

namespace FbddLow.TableSize

def encodePlane (plane : List (List Bool)) : List (Option Bool) :=
  plane.flatMap (fun row => none :: row.map some)

end FbddLow.TableSize


