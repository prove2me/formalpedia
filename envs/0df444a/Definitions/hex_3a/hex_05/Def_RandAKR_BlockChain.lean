-- Prove2me | Definitions.hex_3a.hex_05.Def_RandAKR_BlockChain
-- name    : RandAKR_BlockChain
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T08:18:44.826666+00:00
-- url     : https://prove2.me/theorems/3a051833-3535-5bdf-a6cf-826a5976cde6
-- title:
--   The chain of detached blocks of fixed height
-- statement:
--   Throughout, $g$ is a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, invariant under independent row and column permutations. Write $T=R_{1/3}(g)$, $g^*$ for the dual, $a=\lceil p/\sqrt q\rceil$ and $b=\lceil\sqrt q\rceil$. The two *signs* are $g$ and $g^*$.
--
--   **The chain.** While fewer than $q/2$ columns have been detached, let $U_w$ be the full $a\times w$ block together with the full rectangle on the remaining free lines, with both cross rectangles empty. Take the least $w\ge b$ for which either sign accepts $U_w$, and detach this block on a sign accepting it: there the block is full and its cross rectangles to later lines are empty, and on the opposite sign the values are complementary. Call the terminal rectangle $W$.
--
--   Formally, a chain is a sequence of blocks $D_i=(\text{rows},\text{columns})$ with signs, each with exactly $a$ rows and $w_i\ge b$ columns among the current free lines, such that the chosen sign accepts $U_{w_i}$ and neither sign accepts $U_w$ for any $b\le w<w_i$. It stops once at least $q/2$ columns have been detached.
--
--   For each sign $s$, $M_s$ is a minterm (inclusion-minimal positive input) of that sign contained in the positive completion obtained by filling $W$. For a block $D$,
--   $$e(D)=\sum_{s}\#\{\text{cells of }M_s\text{ lying on a row or a column of }D\}.$$
--   A block is *standard* if its width is exactly $b$. The *first half* of the standard blocks consists of the first $\lfloor K/2\rfloor$ of them, where $K$ is their number.
--
--   This is the combinatorial object on which the proof of the $p\sqrt q$ bound operates.
--
--   **Formalization Note** The background is recorded for the original property $g$; on the dual sign it is the complement outside the free cells.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 10, Section 6.2, paragraphs before Lemma 15, eq. (3), and the choice of the block A before Lemma 16

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

/-!
# The chain of detached blocks of fixed height

Source: X. Sun, C. Wang, arXiv:2612.06110v2, Section 6.2 (construction before Lemma 15).
-/

namespace RandAKR

/-- A finite sequence of blocks (a set of rows and a set of columns), each with a detaching sign
(`true` for the original property, `false` for its dual). -/
structure BlockSeq (p q : ℕ) where
  /-- the number of blocks -/
  m : ℕ
  /-- the rows of each block -/
  rows : Fin m → Finset (Fin p)
  /-- the columns of each block -/
  cols : Fin m → Finset (Fin q)
  /-- the detaching sign of each block, relative to the original property -/
  sign : Fin m → Bool

namespace BlockSeq

variable {p q : ℕ} (C : BlockSeq p q)

/-- The rows remaining after the first `i` blocks have been detached. -/
def remRows (i : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun u => ∀ j : Fin C.m, (j : ℕ) < i → u ∉ C.rows j

/-- The columns remaining after the first `i` blocks have been detached. -/
def remCols (i : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun v => ∀ j : Fin C.m, (j : ℕ) < i → v ∉ C.cols j

/-- The cells fixed to `1`, for the original property, once the first `i` blocks have been detached.
A block detached on the original property is full and has empty cross rectangles to the later lines;
a block detached on the dual is empty and has full cross rectangles to the later lines. -/
def fixedCells (i : ℕ) : Set (Fin p × Fin q) :=
  {c | ∃ j : Fin C.m, (j : ℕ) < i ∧
    ((C.sign j = true ∧ c.1 ∈ C.rows j ∧ c.2 ∈ C.cols j) ∨
      (C.sign j = false ∧
        ((c.1 ∈ C.rows j ∧ c.2 ∈ C.remCols (j + 1)) ∨
          (c.1 ∈ C.remRows (j + 1) ∧ c.2 ∈ C.cols j))))}

/-- The restriction after the first `i` blocks have been detached: the cells of the rectangle on the
remaining lines are free. -/
def restriction (i : ℕ) : Restriction (Set (Fin p × Fin q)) where
  free := rect (C.remRows i) (C.remCols i)
  fixed := C.fixedCells i
  disjoint := by
    rw [Set.disjoint_left]
    rintro c ⟨hu, hv⟩ ⟨j, hj, h⟩
    have hu' := (Finset.mem_filter.mp hu).2 j hj
    have hv' := (Finset.mem_filter.mp hv).2 j hj
    rcases h with ⟨-, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact hu' h
    · exact hu' h
    · exact hv' h

/-- The split `U_w` in the rectangle on the remaining lines: the full block on the rows `A` and the
columns `B`, `|B| = w`, together with the full rectangle on the other remaining lines; both cross
rectangles are empty. -/
def split (i : ℕ) (A : Finset (Fin p)) (B : Finset (Fin q)) : Set (Fin p × Fin q) :=
  rect A B ∪ rect (C.remRows i \ A) (C.remCols i \ B)

/-- The sequence is obtained by the procedure of Section 6.2: while fewer than `q/2` columns have been
detached, choose the least `w ≥ b` for which either sign accepts `U_w`, and detach a block of
height `a` and width `w` on a sign accepting `U_w`. Stop once at least `q/2` columns have been
detached. -/
structure IsChain (g : Set (Fin p × Fin q) → Bool) : Prop where
  rows_subset : ∀ i : Fin C.m, C.rows i ⊆ C.remRows i
  cols_subset : ∀ i : Fin C.m, C.cols i ⊆ C.remCols i
  height : ∀ i : Fin C.m, (C.rows i).card = blockHeight p q
  le_width : ∀ i : Fin C.m, blockWidth q ≤ (C.cols i).card
  accepts : ∀ i : Fin C.m, (C.restriction i).Accepts g (C.sign i) (C.split i (C.rows i) (C.cols i))
  least : ∀ i : Fin C.m, ∀ s : Bool, ∀ A ⊆ C.remRows i, ∀ B ⊆ C.remCols i,
    A.card = blockHeight p q → blockWidth q ≤ B.card → B.card < (C.cols i).card →
      ¬ (C.restriction i).Accepts g s (C.split i A B)
  continues : ∀ i : Fin C.m, 2 * (q - (C.remCols i).card) < q
  stops : q ≤ 2 * (q - (C.remCols C.m).card)

/-- A choice of the fixed minterm `M_s` on the sign `s`: a minterm of `g` (for `s = true`) or of the
dual (for `s = false`) contained in the positive completion obtained by filling the terminal
rectangle `W`. -/
def IsFixedMinterm (g : Set (Fin p × Fin q) → Bool) (s : Bool) (M : Set (Fin p × Fin q)) : Prop :=
  Minimal (fun X => signed g s X = true) M ∧
    M ⊆ (C.restriction C.m).background s ∪ rect (C.remRows C.m) (C.remCols C.m)

/-- `e(D)` for the block `D = i`: the number of cells of the two minterms `M true`, `M false`
incident to its lines, counted separately for each minterm. -/
noncomputable def incidences (M : Bool → Set (Fin p × Fin q)) (i : Fin C.m) : ℕ :=
  ∑ s : Bool, {c ∈ M s | c.1 ∈ C.rows i ∨ c.2 ∈ C.cols i}.ncard

/-- The block `i` is standard: it is an `a × b` block. -/
def IsStandard (i : Fin C.m) : Prop := (C.cols i).card = blockWidth q

/-- The block `i` is one of the first half of the standard blocks. -/
def InFirstHalf (i : Fin C.m) : Prop :=
  C.IsStandard i ∧ 2 * {j | C.IsStandard j ∧ j ≤ i}.ncard ≤ {j | C.IsStandard j}.ncard

end BlockSeq

end RandAKR


