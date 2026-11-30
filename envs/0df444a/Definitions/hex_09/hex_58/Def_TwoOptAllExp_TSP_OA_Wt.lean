-- Prove2me | Definitions.hex_09.hex_58.Def_TwoOptAllExp_TSP_OA_Wt
-- name    : TwoOptAllExp_TSP_OA_Wt
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:55.634664+00:00
-- url     : https://prove2.me/theorems/09586c20-e590-5cc8-986a-b97b4cfa30e5
-- title:
--   Explicit edge-weight table of $G_n$
-- statement:
--   An explicit table of the edges and edge weights of the graph $G_n$ of §4.1.
--
--   With $a=2^{n+2}+3$, $b_i=a\,2^i$ and $c_i=2^{n+1-i}$ (`bW`, `cW`), the function `wtO n u v` lists every edge of $G_n$ once, in a fixed orientation, together with its weight: the interface paths $(T,T'',T')$ and the paths $(C'_i,C''_i,C_i)$, $(D'_i,D''_i,D_i)$ with weight $0$; the ten edges of $F_0$ (weights $a$, $4$, $3$, $a-1$ and $0$); the edges of the upper and lower gadgets of $F_i$, $i\in[n-1]$, with the weights of Table 4 (written with the interface identification $X_i=A'_{i-1}$, $X'_i=A_{i-1}$, $Y_i=B'_{i-1}$, $Y'_i=B_{i-1}$); and the four edges at $C_n$ (weights $a2^n$ and $0$). The symmetric version `wtP n u v` returns the weight of the pair $\{u,v\}$, or nothing if $\{u,v\}$ is not an edge.
--
--   The table agrees with the list-based definition `edgeWeight?` of the construction; it is a convenient normal form for case analysis on the adjacency of $G_n$.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.1 (construction, Table 4), pp. 13-14

import Mathlib
import Definitions.hex_6d.hex_ca.Def_TwoOptAllExp_TSP_Canonical

namespace TwoOptAllExp.TSP

open Pt

/-- `b_i = a 2^i`. -/
def bW (n i : ℕ) : ℕ := aConst n * 2 ^ i
/-- `c_i = 2^(n+1-i)`. -/
def cW (n i : ℕ) : ℕ := 2 ^ (n + 1 - i)

/-- Oriented explicit edge table of `G_n` (each unordered edge appears in exactly one orientation). -/
def wtO (n : ℕ) : Pt → Pt → Option ℕ
  -- interface paths and the paths C'C''C, D'D''D
  | (Kind.A, i), (Kind.A2, j) | (Kind.A2, i), (Kind.A1, j)
  | (Kind.B, i), (Kind.B2, j) | (Kind.B2, i), (Kind.B1, j)
  | (Kind.C1, i), (Kind.C2, j) | (Kind.C2, i), (Kind.C, j) =>
      if i = j ∧ i < n then some 0 else none
  | (Kind.D1, i), (Kind.D2, j) | (Kind.D2, i), (Kind.D, j) =>
      if i = j ∧ 1 ≤ i ∧ i < n then some 0 else none
  -- C_0 / C_n / C_i  with  A-kinds
  | (Kind.C, i), (Kind.A, j) =>
      if i = 0 ∧ j = 0 then some 0 else if i = n ∧ j + 1 = n then some 0 else none
  | (Kind.C, i), (Kind.A1, j) =>
      if i = 0 ∧ j = 0 then some 4 else if i = n ∧ j + 1 = n then some (aConst n * 2 ^ n) else none
  | (Kind.C, i), (Kind.B, j) =>
      if i = 0 ∧ j = 0 then some 3 else if i = n ∧ j + 1 = n then some 0
      else if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 2 else none
  | (Kind.C, i), (Kind.B1, j) =>
      if i = 0 ∧ j = 0 then some 0 else if i = n ∧ j + 1 = n then some 0
      else if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 0
      else if 1 ≤ i ∧ i < n ∧ j = i then some 0 else none
  | (Kind.C, i), (Kind.E, j) => if 1 ≤ i ∧ i < n ∧ j = i then some 1 else none
  -- C'
  | (Kind.C1, i), (Kind.A, j) =>
      if i = 0 ∧ j = 0 then some (aConst n)
      else if 1 ≤ i ∧ i < n ∧ j = i then some 0
      else if 1 ≤ i ∧ i < n ∧ j + 1 = i then some (bW n i - 1) else none
  | (Kind.C1, i), (Kind.A1, j) =>
      if i = 0 ∧ j = 0 then some 0
      else if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 1 else none
  | (Kind.C1, i), (Kind.B, j) => if i = 0 ∧ j = 0 then some 0 else none
  | (Kind.C1, i), (Kind.B1, j) => if i = 0 ∧ j = 0 then some (aConst n - 1) else none
  | (Kind.C1, i), (Kind.D, j) => if 1 ≤ i ∧ i < n ∧ j = i then some 0 else none
  -- upper gadget
  | (Kind.A, i), (Kind.D, j) =>
      if 1 ≤ j ∧ j < n ∧ i = j then some (2 * bW n j - 3)
      else if 1 ≤ j ∧ j < n ∧ i + 1 = j then some (bW n j) else none
  | (Kind.A1, i), (Kind.D, j) =>
      if 1 ≤ j ∧ j < n ∧ i + 1 = j then some (2 * bW n j - 3)
      else if 1 ≤ j ∧ j < n ∧ i = j then some 0 else none
  | (Kind.A1, i), (Kind.A, j) => if 1 ≤ j ∧ j < n ∧ i + 1 = j then some 1 else none
  | (Kind.A, i), (Kind.A1, j) => if 1 ≤ j ∧ j < n ∧ i + 1 = j then some (bW n j) else none
  | (Kind.A1, i), (Kind.A1, j) => if 1 ≤ j ∧ j < n ∧ i + 1 = j then some (2 * bW n j - 3) else none
  | (Kind.A, i), (Kind.A, j) => if 1 ≤ j ∧ j < n ∧ i + 1 = j then some (bW n j - 1) else none
  -- lower gadget
  | (Kind.B, i), (Kind.B1, j) => if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 3 else none
  | (Kind.B1, i), (Kind.E, j) =>
      if 1 ≤ i ∧ i < n ∧ j = i then some (cW n i - 1)
      else if 1 ≤ j ∧ j < n ∧ i + 1 = j then some (cW n j) else none
  | (Kind.B1, i), (Kind.B, j) => if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 1 else none
  | (Kind.D1, i), (Kind.B1, j) => if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 4 else none
  | (Kind.D1, i), (Kind.E, j) => if 1 ≤ i ∧ i < n ∧ j = i then some 0 else none
  | (Kind.E, i), (Kind.B, j) =>
      if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 0
      else if 1 ≤ i ∧ i < n ∧ j = i then some 0 else none
  | (Kind.D1, i), (Kind.B, j) => if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 0 else none
  | (Kind.B1, i), (Kind.D1, j) => if 1 ≤ i ∧ i < n ∧ j = i then some 0 else none
  | (Kind.B1, i), (Kind.B1, j) => if 1 ≤ i ∧ i < n ∧ j + 1 = i then some 0 else none
  | _, _ => none

/-- Symmetric explicit weight of the pair `{u, v}` in `G_n`, or `none` if it is not an edge. -/
def wtP (n : ℕ) (u v : Pt) : Option ℕ := (wtO n u v).or (wtO n v u)

end TwoOptAllExp.TSP


