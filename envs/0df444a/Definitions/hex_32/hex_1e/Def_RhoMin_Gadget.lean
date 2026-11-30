-- Prove2me | Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
-- name    : RhoMin_Gadget
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-11-27T23:33:53.370105+00:00
-- url     : https://prove2.me/theorems/321e888b-aa11-4f1f-a088-72a7be1b5e10
-- title:
--   Gadgets and chains of gadgets as value functions
-- statement:
--   **Gadget.** For a number $r$ and a function $g$ (the values of an interior of size $r$), the gadget $Y(g)$ has size $r + 3$ and values
--
--   $$
--   Y(g) = \bigl(0,\; r+2,\; g(0) + 2,\; g(1) + 2,\; \dots,\; g(r-1) + 2,\; 1\bigr).
--   $$
--
--   **Chain parameters.** An offset $p$, a number $K$ of gadgets, sizes $r_j$, interiors $g_j$ and a flag $\varepsilon$ saying whether one fixed point is appended. The $j$-th gadget starts at
--
--   $$
--   o_j = p + \sum_{i < j} (r_i + 3),
--   $$
--
--   and the named positions are the joint $z_j = o_j$, the gates $a_j = o_j + 1$ and $b_j = o_j + r_j + 2$, the corners $c_j = o_j + 2$ and $w_j = o_j + r_j + 1$, and the interior block $I_j = \{o_j + 2, \dots, o_j + r_j + 1\}$. The set of positions of the chain is $\{p, \dots, o_K - 1\}$, together with $o_K$ if $\varepsilon = 1$.
--
--   **A function fits a chain.** A value function $f : \mathbb N \to \mathbb N$ fits the parameters if $p$ is even and, for every $j < K$: $r_j$ is odd; $g_j$ maps $\{0, \dots, r_j - 1\}$ injectively into itself and fixes $0$ and $r_j - 1$; and $f(o_j + k) = o_j + Y(g_j)(k)$ for all $k < r_j + 3$; and moreover $f(o_K) = o_K$ if $\varepsilon = 1$.
--
--   These definitions describe the permutations built for the upper bound: chains $\mathrm{Ch}(\tau_0, \dots, \tau_{K-1}; \varepsilon)$ of gadgets.
--
--   **Formalization Note** Positions are natural numbers and a chain may sit at any even offset $p$, so that a chain can be the interior of a gadget of a larger chain. The condition "fits" does not ask the interiors to be parity-preserving.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 6, Definitions 4.1-4.3 (Interior, Gadget, Chain) and Section 4.2 (Names and arcs)

import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RhoMin

structure Pieces where
  p : ℕ
  K : ℕ
  r : ℕ → ℕ
  g : ℕ → ℕ → ℕ
  eps : Bool

/-- The values of the gadget Y(g) of size r + 3 (positions 0, 1, 2..r+1, r+2). -/
def gadV (r : ℕ) (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then r + 2 else if k ≤ r + 1 then g (k - 2) + 2 else 1

namespace Pieces

def offs (P : Pieces) (j : ℕ) : ℕ := P.p + ∑ i ∈ Finset.range j, (P.r i + 3)

def toData (P : Pieces) : ChainData where
  K := P.K
  z := P.offs
  a j := P.offs j + 1
  b j := P.offs j + P.r j + 2
  c j := P.offs j + 2
  w j := P.offs j + P.r j + 1
  I j := Finset.Ico (P.offs j + 2) (P.offs j + 2 + P.r j)
  X := Finset.Ico P.p (P.offs P.K + if P.eps then 1 else 0)

end Pieces

structure Fits (f : ℕ → ℕ) (P : Pieces) : Prop where
  peven : P.p % 2 = 0
  rodd : ∀ j < P.K, P.r j % 2 = 1
  gin : ∀ j < P.K, ∀ i < P.r j, P.g j i < P.r j
  ginj : ∀ j < P.K, ∀ i < P.r j, ∀ i' < P.r j, P.g j i = P.g j i' → i = i'
  g0 : ∀ j < P.K, P.g j 0 = 0
  glast : ∀ j < P.K, P.g j (P.r j - 1) = P.r j - 1
  hf : ∀ j < P.K, ∀ k < P.r j + 3, f (P.offs j + k) = P.offs j + gadV (P.r j) (P.g j) k
  heps : P.eps = true → f (P.offs P.K) = P.offs P.K
end RhoMin


