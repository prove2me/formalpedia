-- Prove2me | Definitions.hex_e4.hex_fe.Def_RhoMin_Every
-- name    : RhoMin_Every
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-11-27T23:48:03.898985+00:00
-- url     : https://prove2.me/theorems/e4fec810-ff34-4626-b424-622867ee8a1f
-- title:
--   Two-gadget chains, the balanced odd split, and the family $T(r)$
-- statement:
--   **Chain of two gadgets.** For interiors $g_a, g_b$ of sizes $a, b$, the function with the values of $Y(g_a)$ on positions $0, \dots, a + 2$, the values of $Y(g_b)$ shifted by $a + 3$ on the next $b + 3$ positions, and the identity afterwards. It is the value function of $\mathrm{Ch}(g_a, g_b; \varepsilon)$ for either $\varepsilon$.
--
--   **Balanced odd split.** For an even number $m$ with $h = m/2$, the pair
--
--   $$
--   (a, b) = \begin{cases} (h, h) & \text{if } h \text{ is odd}, \\ (h - 1,\; h + 1) & \text{if } h \text{ is even}. \end{cases}
--   $$
--
--   **The family $T(r)$.** Defined recursively: $T(r)$ is the identity if $r < 9$, and otherwise $T(r)$ is the chain of two gadgets with interiors $T(a)$ and $T(b)$, where $(a, b)$ is the balanced odd split of $r - 7$.
--
--   **Chain parameters of two gadgets** at offset $q$ with sizes $a, b$, interiors $g_a, g_b$ and flag $\varepsilon$, in the format of the chain parameters of the gadget definitions.
--
--   **The three bounds together.** For a value function $f$, a block $S$ with corners $c, w$ and numbers $R, L, M$: $R$ bounds the paths, $L$ bounds the corner paths and $M$ bounds the corner pairs of $S$ in the digraph $D_f$.
--
--   The family $T(r)$ is the balanced recursive construction whose three path quantities grow by an additive constant per level of nesting.
--
--   **Formalization Note** $T(r)$ is defined for every natural number $r$ and is a function on all of $\mathbb N$; the paper uses it for odd $r$ and positions below $r$. For $m = 0$ the first component of the split is $0$ by truncated subtraction; the paper uses the split only for even $m \ge 2$.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 10, Section 7.1 (balanced odd split) and Definition 7.1

import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Mathlib.Data.Nat.Log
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
import Mathlib.Data.Fintype.Inv

namespace RhoMin

/-- Ch(ga, gb; ·) values: gadget Y(ga) (size a + 3), gadget Y(gb) (size b + 3), then the identity. -/
def chain2V (a : ℕ) (ga : ℕ → ℕ) (b : ℕ) (gb : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < a + 3 then gadV a ga i
  else if i < a + 3 + (b + 3) then (a + 3) + gadV b gb (i - (a + 3)) else i

/-- split an even m ≥ 2 into two odd numbers. -/
def spA (m : ℕ) : ℕ := if (m / 2) % 2 = 1 then m / 2 else m / 2 - 1
def spB (m : ℕ) : ℕ := if (m / 2) % 2 = 1 then m / 2 else m / 2 + 1

def T (r : ℕ) : ℕ → ℕ :=
  if h : r < 9 then id
  else chain2V (spA (r - 7)) (T (spA (r - 7))) (spB (r - 7)) (T (spB (r - 7)))
termination_by r
decreasing_by all_goals (simp only [spA, spB]; split_ifs <;> omega)

def cp2 (q a : ℕ) (ga : ℕ → ℕ) (b : ℕ) (gb : ℕ → ℕ) (eps : Bool) : Pieces :=
  ⟨q, 2, fun j => if j = 0 then a else b, fun j => if j = 0 then ga else gb, eps⟩

/-- The three bounds on a block S with corners c, w. -/
abbrev Bnd (f : ℕ → ℕ) (S : Finset ℕ) (c w R L M : ℕ) : Prop :=
  BoundR (Arc f) S R ∧ BoundL (Arc f) S c w L ∧ BoundM (Arc f) S c w M
end RhoMin


