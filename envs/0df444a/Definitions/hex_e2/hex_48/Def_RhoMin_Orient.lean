-- Prove2me | Definitions.hex_e2.hex_48.Def_RhoMin_Orient
-- name    : RhoMin_Orient
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-11-27T22:58:06.077999+00:00
-- url     : https://prove2.me/theorems/e2485c9f-fcfc-49c6-97ef-627d10d118f7
-- title:
--   The digraph $D_\sigma$ of a permutation given by its values
-- statement:
--   Let $f : \mathbb N \to \mathbb N$ be the value function of a permutation, extended to all natural numbers. Two positions $u, v$ are **P-neighbours** if $|u - v| = 1$ and **V-neighbours** if $|f(u) - f(v)| = 1$. The digraph $D_f$ on $\mathbb N$ has an arc
--
--   $$
--   u \to v \quad\text{when}\quad (u, v \text{ are P-neighbours and } u \text{ is even}) \ \text{ or } \ (u, v \text{ are V-neighbours and } u \text{ is odd}).
--   $$
--
--   So every P-edge is directed away from its even end and every V-edge away from its odd end. For a parity-preserving permutation both kinds of edges join positions of different parity, and properly coloured paths become directed paths of this digraph.
--
--   **Formalization Note** The definition is stated for an arbitrary function $f$ on $\mathbb N$, with no parity or bijectivity assumption; those appear as hypotheses of the statements that use it.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 5, Definition 3.1

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

namespace RhoMin

def PN (u v : ℕ) : Prop := u + 1 = v ∨ v + 1 = u
def VN (f : ℕ → ℕ) (u v : ℕ) : Prop := f u + 1 = f v ∨ f v + 1 = f u
def Arc (f : ℕ → ℕ) (u v : ℕ) : Prop := (PN u v ∧ u % 2 = 0) ∨ (VN f u v ∧ u % 2 = 1)
end RhoMin


