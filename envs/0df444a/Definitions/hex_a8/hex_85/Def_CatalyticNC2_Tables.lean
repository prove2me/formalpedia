-- Prove2me | Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
-- name    : CatalyticNC2_Tables
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:04:03.583981+00:00
-- url     : https://prove2.me/theorems/a885b549-e44e-529e-b0fd-729559a6ebd5
-- title:
--   Joint transition tables, the gluing $\star$ and the pivot operator over $\mathbb{F}_2$
-- statement:
--   This file defines the tables on which the Pivot Identity is stated. Fix a product of $w$ matrices $M_0,\dots,M_{w-1}$ of size $W\times W$ over $\mathbb{F}_2$, at positions $0,\dots,w-1$.
--
--   There are $w+1$ **cuts**: cut $c$ lies just before position $c$, so the matrix at position $i$ has its row index at cut $i$ and its column index at cut $i+1$. A **cut state** $s$ assigns a state in $\{0,\dots,W-1\}$ to every cut, and a **table** is an $\mathbb{F}_2$-valued function of cut states. For a set $X$ of positions, a cut is **interior** to $X$ when both neighbouring positions are in $X$, and a **boundary** cut of $X$ when exactly one is. A table **lives on** $X$ when it depends only on the states at the boundary cuts of $X$; these are the left and right end states of the maximal physical intervals of $X$.
--
--   1. The **joint transition table** of $X$ is
--
--   $$T_X(s)=\sum_{t}\ \prod_{i\in X}M_i\bigl(t_i,t_{i+1}\bigr),$$
--
--   the sum over all cut states $t$ that agree with $s$ at every cut not interior to $X$. If $X$ has maximal physical intervals $I_1,\dots,I_r$, with $I_j$ running from cut $a_j$ to cut $b_j$, this is $\prod_{j}\bigl(\prod_{i\in I_j}M_i\bigr)_{s(a_j),\,s(b_j)}$, each inner product taken in increasing order of position.
--
--   2. For sets $A$ and $B$ of positions, a cut is an **internal junction** when one of its neighbouring positions is in $A$ and the other in $B$. The **gluing** of a table $P$ on $A$ with a table $Q$ on $B$ is
--
--   $$(P\star Q)(s)=\sum_{t}P(t)\,Q(t),$$
--
--   the sum over all cut states $t$ that agree with $s$ outside the internal junctions.
--
--   3. Let $x_0,\dots,x_{2k}$ be a cyclic list of $X$, with indices modulo $2k+1$, and let $B_j=\{x_{j+1},\dots,x_{j+k}\}$. Given a table $Y_B$ for every set $B$ of positions, the **pivot operator** is
--
--   $$A_X(Y)=\sum_{q=0}^{2k}\bigl(Y_{B_q}\star M_{x_q}\bigr)\star Y_{B_{q+k}},$$
--
--   where $M_{x}$ denotes the table $s\mapsto M_x(s_x,s_{x+1})$ of the single matrix at position $x$.
--
--   These definitions support the gluing properties and the Pivot Identity, which recovers $T_X$ from two evaluations of $A_X$ on masked tables.
--
--   **Formalization Note** The source indexes a table on $X$ by the end states of the maximal intervals of $X$. Here every table is a function of all $w+1$ cut states, and "lives on $X$" records that only the boundary cuts matter; this avoids a separate index type for every $X$. The gluing takes the two position sets as explicit arguments. The matrices are fixed, so the source's dependence on the hidden vector $h$ is suppressed.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 5 to 6, Section 3, paragraphs "Joint transition tables", "Gluing tables along shared boundaries" and "The pivot operator"

import Mathlib

namespace CatalyticNC2

open Finset

/-- One state in `{0, …, W-1}` at each of the `w + 1` cuts of a product of `w`
matrices. Cut `c` lies immediately before position `c`; the matrix at position `i`
takes its row index at cut `i` and its column index at cut `i + 1`. -/
abbrev CutStates (w W : ℕ) := Fin (w + 1) → Fin W

/-- A table over `𝔽₂` indexed by cut states. -/
abbrev Table (w W : ℕ) := CutStates w W → ZMod 2

variable {w W : ℕ}

/-- Cuts whose right-hand position lies in `X`. -/
def leftCuts (X : Finset (Fin w)) : Finset (Fin (w + 1)) := X.image Fin.castSucc

/-- Cuts whose left-hand position lies in `X`. -/
def rightCuts (X : Finset (Fin w)) : Finset (Fin (w + 1)) := X.image Fin.succ

/-- Cuts strictly inside a maximal physical interval of `X`. -/
def interiorCuts (X : Finset (Fin w)) : Finset (Fin (w + 1)) := leftCuts X ∩ rightCuts X

/-- The two end cuts of each maximal physical interval of `X`. -/
def boundaryCuts (X : Finset (Fin w)) : Finset (Fin (w + 1)) :=
  (leftCuts X \ rightCuts X) ∪ (rightCuts X \ leftCuts X)

/-- The table `P` is indexed by the boundary states of `X` only. -/
def LivesOn (P : Table w W) (X : Finset (Fin w)) : Prop :=
  ∀ s s' : CutStates w W, (∀ c ∈ boundaryCuts X, s c = s' c) → P s = P s'

/-- Sum of `F` over all cut states that agree with `s` outside the cut set `J`. -/
def sumOver (J : Finset (Fin (w + 1))) (s : CutStates w W) (F : Table w W) : ZMod 2 :=
  ∑ t : CutStates w W, if ∀ c, c ∉ J → t c = s c then F t else 0

/-- The table of the single matrix at position `i`. -/
def singleTable (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (i : Fin w) : Table w W :=
  fun s => M i (s i.castSucc) (s i.succ)

/-- The joint transition table `T_X`: on each maximal physical interval of `X` the
matrices are multiplied in increasing order of position, and the entries of these
products are multiplied together. -/
def trueTable (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (X : Finset (Fin w)) :
    Table w W :=
  fun s => sumOver (interiorCuts X) s fun t => ∏ i ∈ X, M i (t i.castSucc) (t i.succ)

/-- Internal junctions of `A` and `B`: cuts with one side in `A` and the other in `B`. -/
def junctionCuts (A B : Finset (Fin w)) : Finset (Fin (w + 1)) :=
  (rightCuts A ∩ leftCuts B) ∪ (rightCuts B ∩ leftCuts A)

/-- The gluing `P ⋆ Q` of a table `P` on `A` and a table `Q` on `B`: multiply the
entries and sum over the shared state at every internal junction. -/
def glue (A B : Finset (Fin w)) (P Q : Table w W) : Table w W :=
  fun s => sumOver (junctionCuts A B) s fun t => P t * Q t

/-- The child arc `B_j = {x_{j+1}, …, x_{j+k}}` of the cyclic list
`x_0, …, x_{N-1}` given by `x_i = σ i`, indices modulo `N`. -/
def childArc (σ : ℕ → Fin w) (N k j : ℕ) : Finset (Fin w) :=
  (range k).image fun i => σ ((j + 1 + i) % N)

/-- The pivot operator `A_X(Y)` for the cyclic list `x_0, …, x_{2k}` of `X`:
the sum over all pivots `x_q` of `Y_{B_q} ⋆ M_{x_q} ⋆ Y_{B_{q+k}}`. -/
def pivotOp (M : Fin w → Matrix (Fin W) (Fin W) (ZMod 2)) (σ : ℕ → Fin w) (k : ℕ)
    (Y : Finset (Fin w) → Table w W) : Table w W :=
  fun s => ∑ q ∈ range (2 * k + 1),
    glue (childArc σ (2 * k + 1) k q ∪ {σ q}) (childArc σ (2 * k + 1) k (q + k))
      (glue (childArc σ (2 * k + 1) k q) {σ q}
        (Y (childArc σ (2 * k + 1) k q)) (singleTable M (σ q)))
      (Y (childArc σ (2 * k + 1) k (q + k))) s

end CatalyticNC2


