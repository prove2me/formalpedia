-- Prove2me | Definitions.hex_9e.hex_39.Def_sudoku16_xor_weight55_exterior_panel_keys
-- name    : sudoku16_xor_weight55_exterior_panel_keys
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:21:03.240927+00:00
-- url     : https://prove2.me/theorems/9e395038-59ad-50c2-ad72-2a211728949c
-- title:
--   Distinguishing panels of the 397 exterior layouts
-- statement:
--   A set separates the 397 catalogue entries if equality on its complete panel words forces equality of the indices. Matches fixes the 128 cells in panels 0, 1, 4, 6, 7, 9, 10 and 13 using their literal signs.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_08.hex_86.Def_sudoku16_xor_weight55_exterior_catalogue
namespace ExteriorKeys
open Weight55Exterior
def panelMask (k : Fin 16) : Nat :=
  (List.range 16).foldl (fun m j => m ||| 2 ^ Weight55Panels.index k.val j) 0
def panel (t : Fin 397) (k : Fin 16) := board t.val &&& panelMask k
def Separates (s : Finset (Fin 16)) : Prop :=
  ∀ u v : Fin 397, (∀ k ∈ s, panel u k = panel v k) → u = v
def required : Finset (Fin 16) := {0, 1, 4, 6, 7, 9, 13}
/-- Both literal signs on the 128 cells of the first eight-panel choice. -/
def keyMask : Nat :=
  ([0,1,4,6,7,9,10,13] : List Nat).foldl (fun acc k =>
    (List.range 16).foldl (fun a j => a ||| (3 <<< (2 * Weight55Panels.index k j))) acc) 0
def Matches (a : Nat → Bool) (t : Fin 397) : Prop :=
  ¬ FastRUP.Sat a (block t.val &&& keyMask)
end ExteriorKeys


