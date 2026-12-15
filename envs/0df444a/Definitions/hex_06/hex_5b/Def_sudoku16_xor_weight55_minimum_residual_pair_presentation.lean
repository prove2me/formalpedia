-- Prove2me | Definitions.hex_06.hex_5b.Def_sudoku16_xor_weight55_minimum_residual_pair_presentation
-- name    : sudoku16_xor_weight55_minimum_residual_pair_presentation
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:22:04.186293+00:00
-- url     : https://prove2.me/theorems/065b233c-5a1d-5bcb-915b-c7a2d617b513
-- title:
--   The unordered pair tests and the optimal 33-pair family
-- statement:
--   Lexicographically index the 91 unordered pairs of distinct exterior panels. A set of tests presents the residual catalogue when a profile belongs to it exactly when its two-panel restriction belongs to every selected projection. This definition includes the explicit 33-element test family.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_88.hex_63.Def_sudoku16_xor_weight55_residual_panel_pairs
namespace ResidualPairMinimum
open ExteriorPairJoin
/-- Lexicographic ordering of the 91 unordered pairs of distinct exterior panels. -/
def pair (e : Fin 91) : Fin 14 × Fin 14 :=
  ([(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (3,4), (3,5), (3,6), (3,7), (3,8), (3,9), (3,10), (3,11), (3,12), (3,13), (4,5), (4,6), (4,7), (4,8), (4,9), (4,10), (4,11), (4,12), (4,13), (5,6), (5,7), (5,8), (5,9), (5,10), (5,11), (5,12), (5,13), (6,7), (6,8), (6,9), (6,10), (6,11), (6,12), (6,13), (7,8), (7,9), (7,10), (7,11), (7,12), (7,13), (8,9), (8,10), (8,11), (8,12), (8,13), (9,10), (9,11), (9,12), (9,13), (10,11), (10,12), (10,13), (11,12), (11,13), (12,13)] : List (Fin 14 × Fin 14))[e.val]!
def Supports (x : Profile) (e : Fin 91) : Prop :=
  ∃ t : Fin 397, Outside t ∧ x (pair e).1 = exteriorRow t (pair e).1 ∧ x (pair e).2 = exteriorRow t (pair e).2
def selectedIndex (e : Fin 33) : Fin 91 := ([0, 1, 2, 3, 7, 9, 10, 12, 14, 18, 21, 22, 23, 26, 29, 32, 36, 37, 41, 47, 49, 50, 51, 55, 59, 67, 69, 72, 73, 80, 82, 83, 88] : List (Fin 91))[e.val]!
def selected : Finset (Fin 91) := Finset.univ.image selectedIndex
def Presents (s : Finset (Fin 91)) : Prop :=
  ∀ x : Profile, (∀ e ∈ s, Supports x e) ↔ Occurs x
end ResidualPairMinimum


