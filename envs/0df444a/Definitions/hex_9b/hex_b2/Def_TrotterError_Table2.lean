-- Prove2me | Definitions.hex_9b.hex_b2.Def_TrotterError_Table2
-- name    : TrotterError_Table2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:27.356365+00:00
-- url     : https://prove2.me/theorems/9bb29c49-27e1-52fe-bf94-cd6059c39cc8
-- title:
--   Table 2: the 81 coefficients c_{i,j,k,l,m} of the fourth-order bound (320) for three summands
-- statement:
--   `table2 i j k l m` is the coefficient $c_{i,j,k,l,m}$ of $\|[H_i,[H_j,[H_k,[H_l,H_m]]]]\|$ in (320): the printed four-decimal number of Table 2 (p. 75) as the exact rational $N/10000$, and $0$ for the index tuples Table 2 does not list. The 81 listed tuples are those with $(l,m)\in\{(2,1),(3,1),(3,2)\}$.
--
--   **Formalization Note** Transcribed from the rendered page and checked entry by entry against the text layer; indices of the Lean function are 0-based.
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Table 2, p. 75

import Mathlib

namespace TrotterError

/-! # Table 2 (arXiv:1912.08854v3, p. 75)

The coefficients `c_{i,j,k,l,m}` of the fourth-order Trotter error bound (320) for three summands.
Each entry is `((i, j, k, l, m), N)` with `1`-based summand indices, meaning that the coefficient of
`‖[H_i, [H_j, [H_k, [H_l, H_m]]]]‖` is the printed four-decimal number `N / 10000`. The 81 entries
are those of Table 2, in the order of the page read row by row (three columns per row); every
index tuple not in the table has coefficient `0`. -/

/-- The 81 printed entries of Table 2, p. 75: `((i, j, k, l, m), N)` stands for
`c_{i,j,k,l,m} = N / 10000`. -/
def table2Entries : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  [
    ((1, 1, 1, 2, 1), 47),
    ((1, 1, 1, 3, 1), 47),
    ((1, 1, 1, 3, 2), 43),
    ((1, 1, 2, 2, 1), 57),
    ((1, 1, 2, 3, 1), 57),
    ((1, 1, 2, 3, 2), 57),
    ((1, 1, 3, 2, 1), 57),
    ((1, 1, 3, 3, 1), 57),
    ((1, 1, 3, 3, 2), 57),
    ((1, 2, 1, 2, 1), 46),
    ((1, 2, 1, 3, 1), 46),
    ((1, 2, 1, 3, 2), 35),
    ((1, 2, 2, 2, 1), 74),
    ((1, 2, 2, 3, 1), 70),
    ((1, 2, 2, 3, 2), 62),
    ((1, 2, 3, 2, 1), 82),
    ((1, 2, 3, 3, 1), 82),
    ((1, 2, 3, 3, 2), 82),
    ((1, 3, 1, 2, 1), 46),
    ((1, 3, 1, 3, 1), 46),
    ((1, 3, 1, 3, 2), 35),
    ((1, 3, 2, 2, 1), 70),
    ((1, 3, 2, 3, 1), 58),
    ((1, 3, 2, 3, 2), 46),
    ((1, 3, 3, 2, 1), 82),
    ((1, 3, 3, 3, 1), 74),
    ((1, 3, 3, 3, 2), 74),
    ((2, 1, 1, 2, 1), 150),
    ((2, 1, 1, 3, 1), 150),
    ((2, 1, 1, 3, 2), 141),
    ((2, 1, 2, 2, 1), 161),
    ((2, 1, 2, 3, 1), 161),
    ((2, 1, 2, 3, 2), 161),
    ((2, 1, 3, 2, 1), 161),
    ((2, 1, 3, 3, 1), 161),
    ((2, 1, 3, 3, 2), 161),
    ((2, 2, 1, 2, 1), 239),
    ((2, 2, 1, 3, 1), 239),
    ((2, 2, 1, 3, 2), 212),
    ((2, 2, 2, 2, 1), 315),
    ((2, 2, 2, 3, 1), 306),
    ((2, 2, 2, 3, 2), 290),
    ((2, 2, 3, 2, 1), 303),
    ((2, 2, 3, 3, 1), 303),
    ((2, 2, 3, 3, 2), 303),
    ((2, 3, 1, 2, 1), 179),
    ((2, 3, 1, 3, 1), 179),
    ((2, 3, 1, 3, 2), 153),
    ((2, 3, 2, 2, 1), 232),
    ((2, 3, 2, 3, 1), 206),
    ((2, 3, 2, 3, 2), 179),
    ((2, 3, 3, 2, 1), 259),
    ((2, 3, 3, 3, 1), 241),
    ((2, 3, 3, 3, 2), 241),
    ((3, 1, 1, 2, 1), 204),
    ((3, 1, 1, 3, 1), 204),
    ((3, 1, 1, 3, 2), 186),
    ((3, 1, 2, 2, 1), 225),
    ((3, 1, 2, 3, 1), 225),
    ((3, 1, 2, 3, 2), 217),
    ((3, 1, 3, 2, 1), 225),
    ((3, 1, 3, 3, 1), 225),
    ((3, 1, 3, 3, 2), 225),
    ((3, 2, 1, 2, 1), 423),
    ((3, 2, 1, 3, 1), 423),
    ((3, 2, 1, 3, 2), 377),
    ((3, 2, 2, 2, 1), 585),
    ((3, 2, 2, 3, 1), 571),
    ((3, 2, 2, 3, 2), 537),
    ((3, 2, 3, 2, 1), 502),
    ((3, 2, 3, 3, 1), 502),
    ((3, 2, 3, 3, 2), 502),
    ((3, 3, 1, 2, 1), 423),
    ((3, 3, 1, 3, 1), 423),
    ((3, 3, 1, 3, 2), 377),
    ((3, 3, 2, 2, 1), 681),
    ((3, 3, 2, 3, 1), 641),
    ((3, 3, 2, 3, 2), 601),
    ((3, 3, 3, 2, 1), 648),
    ((3, 3, 3, 3, 1), 621),
    ((3, 3, 3, 3, 2), 628)
  ]

/-- The coefficient `c_{i,j,k,l,m}` of (320) with `0`-based indices `i, …, m : Fin 3`
(`i` stands for the paper's `H_{i+1}`): `N / 10000` for the Table 2 entry of
`(i+1, j+1, k+1, l+1, m+1)`, and `0` for index tuples not listed in Table 2. -/
def table2 (i j k l m : Fin 3) : ℚ :=
  match table2Entries.lookup (i.val + 1, j.val + 1, k.val + 1, l.val + 1, m.val + 1) with
  | some N => (N : ℚ) / 10000
  | none => 0

end TrotterError


