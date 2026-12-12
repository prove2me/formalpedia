-- Prove2me | Definitions.hex_dc.hex_21.Def_VSPSqrt_Protocol
-- name    : VSPSqrt_Protocol
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:34:39.242541+00:00
-- url     : https://prove2.me/theorems/dc219cf1-2229-5eef-b3ed-32c59d6ab782
-- title:
--   Measurable public-coin two-party protocols and rectangle partitions
-- statement:
--   Let $X$ and $Y$ be the input sets of Alice and Bob, and let $\Omega$ be a set of public random strings.
--
--   A **protocol** is a finite binary tree of one of five kinds:
--
--   1. an Alice output leaf $\mathrm{out}:\Omega\times X\to\{0,1\}$;
--   2. a Bob output leaf $\mathrm{out}:\Omega\times Y\to\{0,1\}$;
--   3. a coin node $s:\Omega\to\{0,1\}$ with two subtrees;
--   4. an Alice node $m:\Omega\times X\to\{0,1\}$ with two subtrees;
--   5. a Bob node $m:\Omega\times Y\to\{0,1\}$ with two subtrees.
--
--   Running it on $(\omega,x,y)$ follows the subtree selected by each bit (bit $1$ selects the second subtree) and returns the bit at the leaf reached.
--
--   - The **cost** is the largest number of Alice and Bob nodes on any root-to-leaf path. Coin nodes cost nothing and leaves cost nothing.
--   - The protocol is **measurable** if every node and leaf function is jointly measurable on $\Omega\times X$, $\Omega\times Y$ or $\Omega$.
--   - It has its **output in the transcript** if every leaf is constant. The answer is then determined by the path, that is, by the rectangle of inputs reaching it.
--
--   A **complete rectangle partition with at most $2^d$ cells** of $X\times Y$ is a family $(A_i\times B_i)_{i<m}$ with $m\le2^d$, each $A_i\subseteq X$ and $B_i\subseteq Y$ measurable, such that every $(x,y)$ lies in exactly one $A_i\times B_i$. Empty cells are allowed.
--
--   These are the protocol model of Section 1 and the rectangle partitions of Section 2.1. A deterministic protocol of cost $d$ induces such a partition.
--
--   **Formalization Note.** Measuring cost by the tree's communication depth is equivalent to worst-case communication: branches that no input reaches can be pruned. The type of $\Omega$ is arbitrary.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 1, p. 1 (communication model) and Section 2.1, p. 5 (deterministic protocols, complete rectangle partitions, output bit in the transcript)

import Mathlib

/-!
# Two-party protocols with measurable messages and public randomness

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 1 (p. 1, the communication model) and Section 2.1
(protocols, complete rectangle partitions).
-/

namespace VSPSqrt

open MeasureTheory

/-- A two-party protocol tree with public randomness `Ω`, Alice's input in `X` and Bob's
input in `Y`.

* `outA out`: the execution stops and Alice outputs `out ω x`;
* `outB out`: the execution stops and Bob outputs `out ω y`;
* `coin s p₀ p₁`: the execution continues in `p₁` if the public bit `s ω` is `true`, and in
  `p₀` otherwise (no communication);
* `alice m p₀ p₁`: Alice sends the bit `m ω x`, and the execution continues in `p₁` if the bit
  is `true` and in `p₀` otherwise;
* `bob m p₀ p₁`: Bob sends the bit `m ω y`, likewise. -/
inductive Protocol (Ω X Y : Type) : Type
  | outA (out : Ω → X → Bool)
  | outB (out : Ω → Y → Bool)
  | coin (s : Ω → Bool) (p₀ p₁ : Protocol Ω X Y)
  | alice (m : Ω → X → Bool) (p₀ p₁ : Protocol Ω X Y)
  | bob (m : Ω → Y → Bool) (p₀ p₁ : Protocol Ω X Y)

namespace Protocol

variable {Ω X Y : Type}

/-- The output of the protocol on public randomness `ω` and inputs `x`, `y`. -/
def run : Protocol Ω X Y → Ω → X → Y → Bool
  | outA out, ω, x, _ => out ω x
  | outB out, ω, _, y => out ω y
  | coin s p₀ p₁, ω, x, y => if s ω then p₁.run ω x y else p₀.run ω x y
  | alice m p₀ p₁, ω, x, y => if m ω x then p₁.run ω x y else p₀.run ω x y
  | bob m p₀ p₁, ω, x, y => if m ω y then p₁.run ω x y else p₀.run ω x y

/-- The worst-case communication cost: the largest number of `alice`/`bob` nodes on a path
from the root to a leaf. Public coin nodes are free. -/
def cost : Protocol Ω X Y → ℕ
  | outA _ => 0
  | outB _ => 0
  | coin _ p₀ p₁ => max p₀.cost p₁.cost
  | alice _ p₀ p₁ => 1 + max p₀.cost p₁.cost
  | bob _ p₀ p₁ => 1 + max p₀.cost p₁.cost

/-- Every message, public coin and output function is jointly measurable in the public
randomness and the sender's input. -/
def IsMeasurable [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] :
    Protocol Ω X Y → Prop
  | outA out => Measurable (Function.uncurry out)
  | outB out => Measurable (Function.uncurry out)
  | coin s p₀ p₁ => Measurable s ∧ p₀.IsMeasurable ∧ p₁.IsMeasurable
  | alice m p₀ p₁ => Measurable (Function.uncurry m) ∧ p₀.IsMeasurable ∧ p₁.IsMeasurable
  | bob m p₀ p₁ => Measurable (Function.uncurry m) ∧ p₀.IsMeasurable ∧ p₁.IsMeasurable

/-- The output is part of the transcript: every leaf outputs a constant bit. -/
def OutputInTranscript : Protocol Ω X Y → Prop
  | outA out => ∃ b, ∀ ω x, out ω x = b
  | outB out => ∃ b, ∀ ω y, out ω y = b
  | coin _ p₀ p₁ => p₀.OutputInTranscript ∧ p₁.OutputInTranscript
  | alice _ p₀ p₁ => p₀.OutputInTranscript ∧ p₁.OutputInTranscript
  | bob _ p₀ p₁ => p₀.OutputInTranscript ∧ p₁.OutputInTranscript

end Protocol

/-- A complete partition of `X × Y` into at most `2 ^ d` measurable rectangles
`A i × B i` (`i < m`): every point lies in exactly one rectangle. Empty rectangles are
allowed. -/
structure RectPartition (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (d : ℕ) where
  /-- The number of rectangles. -/
  m : ℕ
  card_le : m ≤ 2 ^ d
  /-- Alice's side of the `i`-th rectangle. -/
  A : Fin m → Set X
  /-- Bob's side of the `i`-th rectangle. -/
  B : Fin m → Set Y
  measurableSet_A : ∀ i, MeasurableSet (A i)
  measurableSet_B : ∀ i, MeasurableSet (B i)
  existsUnique : ∀ x y, ∃! i, x ∈ A i ∧ y ∈ B i

end VSPSqrt


