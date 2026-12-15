-- Prove2me | Definitions.hex_88.hex_63.Def_sudoku16_xor_weight55_residual_panel_pairs
-- name    : sudoku16_xor_weight55_residual_panel_pairs
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:14:34.404818+00:00
-- url     : https://prove2.me/theorems/88631c3e-1669-5b1a-86ff-9492ebba0e6b
-- title:
--   The 34 panel pairs of the residual exterior catalogue
-- statement:
--   The fourteen labelled exterior panels carry sixteen-bit words. Each specified pair is supported if one of the 349 catalogue rows outside the eight-cell branch agrees on both words. A profile occurs if a single eligible row agrees on all fourteen panels.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family
import Mathlib.Data.Nat.BinaryRec
namespace ExteriorPairJoin
abbrev Profile := Fin 14 → Nat
def panel (p : Fin 14) : Nat := ([0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Nat)[p.val]!
def read (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.bit (f 0) (read (fun j => f (j+1)) n)
def words (a : Nat → Bool) (p : Fin 14) : Nat :=
  read (fun j => a (Weight55Panels.index (panel p) j)) 16
def exteriorRow (t : Fin 397) := words (Weight55Exterior.layout t)
abbrev Outside (t : Fin 397) := ¬ Weight55Switch.Anchored (Weight55Exterior.layout t)
def edge (e : Fin 34) : Fin 14 × Fin 14 :=
  ([(0,1), (0,2), (0,3), (0,4), (0,5), (0,8), (0,10), (0,13), (1,7), (1,9), (1,11), (1,12), (2,4), (2,7), (2,10), (2,11), (3,4), (3,9), (3,10), (3,11), (3,12), (4,5), (4,8), (4,9), (4,10), (5,6), (5,12), (6,9), (6,10), (6,11), (6,13), (7,10), (8,13), (9,12)] : List (Fin 14 × Fin 14))[e.val]!
def PairOK (x : Profile) (e : Fin 34) : Prop :=
  ∃ t : Fin 397, Outside t ∧ x (edge e).1 = exteriorRow t (edge e).1 ∧ x (edge e).2 = exteriorRow t (edge e).2
def Occurs (x : Profile) : Prop := ∃ t : Fin 397, Outside t ∧ ∀ p, x p = exteriorRow t p
end ExteriorPairJoin


