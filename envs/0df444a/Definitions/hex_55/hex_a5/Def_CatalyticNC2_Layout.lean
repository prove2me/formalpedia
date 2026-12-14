-- Prove2me | Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
-- name    : CatalyticNC2_Layout
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:36:21.412843+00:00
-- url     : https://prove2.me/theorems/55a5efb8-4232-5e92-8cf9-8edd522a2519
-- title:
--   Layout of the simulation memory on the catalytic tape
-- statement:
--   This file fixes where the buffers and banks of the catalytic circuit-evaluation algorithm are stored on the catalytic tape, and how an abstract memory is read off a tape.
--
--   Fix $G$ gates, slab depth $b$ and $L$ slabs. Put $E=2^{b+1}$ (the number of cuts of a matrix word) and $W=2^b$ (the number of stack states).
--
--   1. **End cuts.** For a set $X$ of positions with maximal physical intervals $[a_1,b_1),\dots,[a_r,b_r)$ in increasing order, its list of end cuts is $a_1,b_1,a_2,b_2,\dots,a_r,b_r$.
--
--   2. **State numbers.** A stack state is named by the number whose binary digits are the bits of the padded stack, bottom of the stack as least significant bit.
--
--   3. **Addresses.** The buffer of slab $s$ ($1\le s\le L+1$) keeps the bit of gate $g$ at address $(s-1)G+g$. After the $(L+1)G$ buffer cells come the banks, ordered by slab $s$ ($1\le s\le L$), level $j$ ($1\le j\le b$) and gate $g$, each with a block of $E^{128}W^{128}$ cells. Inside the block of $(s,j,g)$, the mask bit of a set $X$ at cut states $\sigma$ is at offset
--   $$\operatorname{code}_E(X)\cdot W^{128}+\operatorname{code}_W(X,\sigma),$$
--   where $\operatorname{code}_E(X)$ is the list of end cuts of $X$ read as digits in base $E$ and $\operatorname{code}_W(X,\sigma)$ is the list of the state numbers of $\sigma$ at those cuts read as digits in base $W$ (least significant digit first).
--
--   4. **Used cells.** A cell is *used* when it is a buffer cell of a gate, or the cell of some slab, level, gate, set $X$ of the family $F_j$ and cut states $\sigma$.
--
--   5. **The memory on a tape.** For a tape content, the stored memory has, as buffer of slab $s$, the gate bits read at the buffer addresses, and as bank of slab $s$ at level $j$, for each gate and each set $X\in F_j$, the mask table whose value at $\sigma$ is the bit at the address above. All other components are zero.
--
--   A table read this way depends only on the states at the end cuts of its set, which are its boundary cuts.
--
--   **Formalization Note** The layout reserves room for $64$ interval pairs and $128$ boundary states per set; cells whose codes do not come from a set of the family are never used. The scan counter of the abstract memory is not stored.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, Section 4, paragraph "Resources and uniformity" (padded endpoint-indexed table layout), and p. 5, "Joint transition tables" (flat tables of $W^{2r}$ bits)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm

namespace CatalyticNC2

open Finset

/-- The end cuts of the maximal physical intervals of `X`, in increasing order and
interleaved as `a₁, b₁, a₂, b₂, …`: the `i`-th maximal interval occupies the
positions `aᵢ, …, bᵢ - 1`. -/
def endCuts {w : ℕ} (X : Finset (Fin w)) : List ℕ :=
  (((X.filter fun x => ∀ y ∈ X, y.val + 1 ≠ x.val).image fun x => x.val).sort (· ≤ ·)).zip
      (((X.filter fun x => ∀ y ∈ X, x.val + 1 ≠ y.val).image fun x => x.val + 1).sort (· ≤ ·))
    |>.flatMap fun p => [p.1, p.2]

/-- The number that names the stack state `q` in the program: the padded stack
read as a binary number, bottom of the stack as least significant bit. -/
noncomputable def stateNum (b : ℕ) (q : Fin (2 ^ b)) : ℕ :=
  ∑ k : Fin b, if (stateEquiv b).symm q k then 2 ^ k.val else 0

/-- The layout of the simulation's memory on the catalytic tape, for `G` gates,
slab depth `b` and `L` slabs. -/
structure Layout where
  G : ℕ
  b : ℕ
  L : ℕ

namespace Layout

/-- Number of possible end-cut values: cuts `0, …, 2 ^ (b+1) - 1`. -/
def E (ly : Layout) : ℕ := 2 ^ (ly.b + 1)

/-- Number of stack states. -/
def W (ly : Layout) : ℕ := 2 ^ ly.b

/-- Number of cells reserved for the masks of one gate in one bank: one cell for
every code of a set (64 end-cut pairs) and every code of its boundary states. -/
def block (ly : Layout) : ℕ := ly.E ^ 128 * ly.W ^ 128

/-- Address of the bit of gate `g` in the buffer of slab `s` (`1 ≤ s ≤ L + 1`). -/
def bufAddr (ly : Layout) (s g : ℕ) : ℕ := (s - 1) * ly.G + g

/-- Address of the mask bit of slab `s` (`1 ≤ s ≤ L`), level `j` (`1 ≤ j ≤ b`), gate
`g`, set `X` and cut states `σ`: after the buffers, banks are laid out by slab,
level and gate; inside a block the cell is selected by the end cuts of `X` written
in base `E` and by the states at those cuts written in base `W`. -/
noncomputable def bankAddr (ly : Layout) (s j g : ℕ)
    (X : Finset (Fin (2 ^ (ly.b + 1) - 1)))
    (σ : CutStates (2 ^ (ly.b + 1) - 1) (2 ^ ly.b)) : ℕ :=
  (ly.L + 1) * ly.G + (((s - 1) * ly.b + (j - 1)) * ly.G + g) * ly.block +
    Nat.ofDigits ly.E (endCuts X) * ly.W ^ 128 +
    Nat.ofDigits ly.W ((endCuts X).map fun c =>
      stateNum ly.b (σ ⟨min c (2 ^ (ly.b + 1) - 1), by omega⟩))

/-- Total number of cells of the layout. -/
def size (ly : Layout) : ℕ := (ly.L + 1) * ly.G + ly.L * ly.b * ly.G * ly.block

/-- The cell at address `a` holds a bit of the simulation's memory: a buffer bit,
or the mask bit of a set of the level's family. -/
def Used (ly : Layout) (a : ℕ) : Prop :=
  (∃ s g, 1 ≤ s ∧ s ≤ ly.L + 1 ∧ g < ly.G ∧ a = ly.bufAddr s g) ∨
  (∃ s j g X σ, 1 ≤ s ∧ s ≤ ly.L ∧ 1 ≤ j ∧ j ≤ ly.b ∧ g < ly.G ∧ InLevel j X ∧
    a = ly.bankAddr s j g X σ)

end Layout

/-- The abstract memory stored on a catalytic tape. The buffer of slab `s`
(`1 ≤ s ≤ L + 1`) has the bit of gate `g` at `bufAddr s g`. The bank of slab `s`
(`1 ≤ s ≤ L`) at level `j` (`1 ≤ j ≤ b`) has, for gate `g` and a set `X` of the
family `F_j`, the mask table whose value at cut states `σ` is the bit at
`bankAddr s j g X σ`. All other components are zero. -/
noncomputable def memOf (ly : Layout) (cat : List Bool) : SlabMem (Cell ly.G ly.b) where
  buf := fun s =>
    (fun g => if 1 ≤ s ∧ s ≤ ly.L + 1 ∧ cat.getD (ly.bufAddr s g.val) false then 1 else 0, 0)
  bank := fun s j =>
    (0, fun g X σ => open Classical in
      if 1 ≤ s ∧ s ≤ ly.L ∧ 1 ≤ j ∧ j ≤ ly.b ∧ InLevel j X ∧
        cat.getD (ly.bankAddr s j g.val X σ) false then 1 else 0)
  calls := 0

end CatalyticNC2


