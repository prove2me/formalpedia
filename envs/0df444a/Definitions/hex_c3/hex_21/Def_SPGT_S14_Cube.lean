-- Prove2me | Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
-- name    : SPGT_S14_Cube
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:39:36.479603+00:00
-- url     : https://prove2.me/theorems/c321f064-5ab4-5503-96a7-9901ec7128ed
-- title:
--   CRST §14: squares, cubes, maximal cubes, minor and major attachment shapes
-- statement:
--   Vocabulary of CRST §14 (the double diamond). Let $G$ be a graph and $A,B$ disjoint vertex sets.
--
--   1. A **square** in $(A,B)$ is a hole $a_1$-$b_1$-$b_2$-$a_2$-$a_1$ of length four with $a_1,a_2\in A$ and $b_1,b_2\in B$; an **antisquare** is a square of $\overline G$.
--   2. $(A,B)$ is **square-connected** if $|A|,|B|\ge 2$, and for every partition $(X,Y)$ of $A$ (resp. of $B$) into nonempty sets there is a square $a_1$-$b_1$-$b_2$-$a_2$-$a_1$ with $a_1\in X,a_2\in Y$ (resp. $b_1\in X,b_2\in Y$). It is **antisquare-connected** if it is square-connected in $\overline G$.
--   3. A **cube** is a quadruple $(A,B,C,D)$ of pairwise disjoint nonempty sets such that $A$ is complete to $C$, $B$ is complete to $D$, $A$ is anticomplete to $D$, $B$ is anticomplete to $C$, $(A,B)$ is square-connected and $(C,D)$ is antisquare-connected. It is **maximal** if no other cube $(A',B',C',D')$ has $A\subseteq A'$, $B\subseteq B'$, $C\subseteq C'$, $D\subseteq D'$.
--   4. For a set $F$, its **attachments** are the vertices of $A\cup B\cup C\cup D$ with a neighbour in $F$.
--   5. A set $X$ of attachments has **minor shape** if $X$ is a subset of one of $A\cup B$, $C\cup D$, $A\cup C$, $B\cup D$ and $X\cap(A\cup C)$ is complete to $X\cap(B\cup D)$; it has **major shape** if $X$ includes one of $A\cup B$, $C\cup D$, $A\cup D$, $B\cup C$ and $(A\cup D)\setminus X$ is anticomplete to $(B\cup C)\setminus X$ (the two outcomes of CRST 14.1).
--
--   **Formalization Note.** Sets are `Set V`; the antisquare notions are the square notions applied to `Gᶜ`.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), §14, pp. 155–157 (definitions of square, square-connected, cube, maximal cube; Theorem 14.1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core

namespace SPGT.S14

open StrongPerfectGraph.Main

variable {V : Type*}

/-- A square in `(A, B)` (CRST §14): a hole `a₁-b₁-b₂-a₂-a₁` of length four with
`a₁, a₂ ∈ A` and `b₁, b₂ ∈ B`. Applied to `Gᶜ` this is an antisquare. -/
def IsSquare (G : SimpleGraph V) (A B : Set V) (a1 b1 b2 a2 : V) : Prop :=
  a1 ∈ A ∧ a2 ∈ A ∧ b1 ∈ B ∧ b2 ∈ B ∧
    G.Adj a1 b1 ∧ G.Adj b1 b2 ∧ G.Adj b2 a2 ∧ G.Adj a2 a1 ∧ ¬ G.Adj a1 b2 ∧ ¬ G.Adj b1 a2

/-- `(A, B)` is square-connected: `|A|, |B| ≥ 2`, and every bipartition of `A` (resp. `B`) into
two nonempty parts is crossed by a square. -/
def IsSquareConnected (G : SimpleGraph V) (A B : Set V) : Prop :=
  (∃ x ∈ A, ∃ y ∈ A, x ≠ y) ∧ (∃ x ∈ B, ∃ y ∈ B, x ≠ y) ∧
  (∀ X ⊆ A, X.Nonempty → (A \ X).Nonempty →
    ∃ a1 b1 b2 a2, IsSquare G A B a1 b1 b2 a2 ∧ a1 ∈ X ∧ a2 ∉ X) ∧
  (∀ X ⊆ B, X.Nonempty → (B \ X).Nonempty →
    ∃ a1 b1 b2 a2, IsSquare G A B a1 b1 b2 a2 ∧ b1 ∈ X ∧ b2 ∉ X)

/-- `(A, B, C, D)` is a cube in `G` (CRST §14): pairwise disjoint nonempty sets, `A` complete
to `C`, `B` complete to `D`, `A` anticomplete to `D`, `B` anticomplete to `C`, `(A, B)`
square-connected and `(C, D)` antisquare-connected (square-connected in `Gᶜ`). -/
def IsCube (G : SimpleGraph V) (A B C D : Set V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
  (∀ a ∈ A, ∀ c ∈ C, G.Adj a c) ∧ (∀ b ∈ B, ∀ d ∈ D, G.Adj b d) ∧
  (∀ a ∈ A, ∀ d ∈ D, ¬ G.Adj a d) ∧ (∀ b ∈ B, ∀ c ∈ C, ¬ G.Adj b c) ∧
  IsSquareConnected G A B ∧ IsSquareConnected Gᶜ C D

/-- A maximal cube: no cube properly extends it componentwise. -/
def IsMaximalCube (G : SimpleGraph V) (A B C D : Set V) : Prop :=
  IsCube G A B C D ∧
    ∀ A' B' C' D' : Set V, IsCube G A' B' C' D' → A ⊆ A' → B ⊆ B' → C ⊆ C' → D ⊆ D' →
      A = A' ∧ B = B' ∧ C = C' ∧ D = D'

/-- The attachments in `A ∪ B ∪ C ∪ D` of a set `F`: vertices of the cube with a neighbour
in `F`. -/
def Attach (G : SimpleGraph V) (A B C D F : Set V) : Set V :=
  {x | (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) ∧ ∃ f ∈ F, G.Adj f x}

/-- The "minor" alternative of CRST 14.1/14.2 for an attachment set `X`: `X` is contained in one
of `A ∪ B, C ∪ D, A ∪ C, B ∪ D`, and `X ∩ (A ∪ C)` is complete to `X ∩ (B ∪ D)`. -/
def MinorShape (G : SimpleGraph V) (A B C D X : Set V) : Prop :=
  (X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) ∧
    ∀ x ∈ X ∩ (A ∪ C), ∀ y ∈ X ∩ (B ∪ D), G.Adj x y

/-- The "major" alternative of CRST 14.1 for an attachment set `X`: `X` includes one of
`A ∪ B, C ∪ D, A ∪ D, B ∪ C`, and `(A ∪ D) \ X` is anticomplete to `(B ∪ C) \ X`. -/
def MajorShape (G : SimpleGraph V) (A B C D X : Set V) : Prop :=
  (A ∪ B ⊆ X ∨ C ∪ D ⊆ X ∨ A ∪ D ⊆ X ∨ B ∪ C ⊆ X) ∧
    ∀ x ∈ (A ∪ D) \ X, ∀ y ∈ (B ∪ C) \ X, ¬ G.Adj x y

end SPGT.S14


