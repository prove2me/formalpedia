-- Prove2me | Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
-- name    : CatalyticNC2_Translator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:37:33.60252+00:00
-- url     : https://prove2.me/theorems/ac720b4f-6fc1-5355-98af-fe73ed11e814
-- title:
--   Level families $F_j$, balanced order systems and the level operators $A^{(j)}$, $T^{(j)}$
-- statement:
--   This file defines the objects of the $d$-level algorithm for one matrix word: the families of position sets, the choice of cyclic orders, and the vectors of pivot operators and true tables at each level.
--
--   Fix $w$ positions and $W$ states, and matrices $M_i(v)$ of size $W\times W$ over $\mathbb{F}_2$ that depend on a vector $v$.
--
--   1. **Level families.** A set $X$ of positions belongs to $F_j$ when $|X|=2^j-1$ and $X$ is a union of at most $64$ physical intervals.
--
--   2. **Balanced order systems.** A choice $\mathrm{ord}$ of a cyclic list for every set of positions is a *balanced system* when, for every $j\ge 0$ and every $X\in F_{j+2}$, the list $\mathrm{ord}(X)$ enumerates $X$ without repetition and each of its child arcs $B_q$ of $2^{j+1}-1$ cyclically consecutive elements belongs to $F_{j+1}$.
--
--   3. **True tables.** $T^{(j)}(v)$ is the family, indexed by all sets $X$ of positions, whose component at $X\in F_j$ is the joint transition table $T_X$ of the matrices $M_i(v)$; components at other sets are $0$.
--
--   4. **Level operators.** $A^{(j)}(Y,v)$ is the family whose component at $X\in F_j$ is
--
--   $$A^{(1)}(Y,v)_X=T_X\quad(j=1),\qquad A^{(j)}(Y,v)_X=A_X(Y)\ \text{for the cyclic list }\mathrm{ord}(X)\quad(j\ge 2),$$
--
--   where $A_X$ is the pivot operator with the matrices $M_i(v)$, reading the masks $Y_B$ on the child arcs of $X$. Components at sets outside $F_j$ are $0$.
--
--   These are the operators to which the descent-and-ascent schedule is applied.
--
--   **Formalization Note** Masks and tables are indexed by all sets of positions; the components outside the relevant family are zero or unused. The cyclic orders are a parameter with a stated property, not a fixed construction; the Balanced-Order Lemma shows that such a system exists.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4, paragraph "The general d-level algorithm" (families $F_j$, banks $Y^{(j)}$, vectors $T^{(j)}$ and $A^{(j)}$)

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule

namespace CatalyticNC2

open Finset

variable {w W : ℕ}

/-- Membership in the family `F_j`: the set of positions has size `2 ^ j - 1` and
is a union of at most 64 physical intervals. -/
def InLevel (j : ℕ) (X : Finset (Fin w)) : Prop :=
  X.card = 2 ^ j - 1 ∧ IsUnionOfIntervals 64 (X.map Fin.valEmbedding)

/-- A choice of cyclic order for every set of positions such that, for every set
`X` in a family `F_{j+2}`, `ord X` lists `X` without repetition and each of its
child arcs `B_q` (of `2 ^ (j+1) - 1` cyclically consecutive elements) belongs to
`F_{j+1}`. -/
def IsBalancedSystem (ord : Finset (Fin w) → ℕ → Fin w) : Prop :=
  ∀ (j : ℕ) (X : Finset (Fin w)), InLevel (j + 2) X →
    Set.BijOn (ord X) (range X.card) X ∧
      ∀ q, InLevel (j + 1) (childArc (ord X) X.card (2 ^ (j + 1) - 1) q)

/-- The vector `T^{(j)}` of true tables at level `j`: the joint transition table
`T_X` for every `X` in `F_j` (and zero for every other set). The matrices are
`Mh v`, depending on the vector `v`. -/
noncomputable def levelTrue {V : Type*} (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (j : ℕ) (v : V) : Finset (Fin w) → Table w W :=
  open Classical in fun X => if InLevel j X then trueTable (Mh v) X else 0

/-- The vector `A^{(j)}(Y, v)` of level-`j` operators. At level 1 it is the vector
of single-matrix tables. At a level `j ≥ 2` its component at a set `X` in `F_j` is
the pivot operator of `X` for the cyclic order `ord X`, reading the masks `Y` on
the child arcs. Components at sets outside `F_j` are zero. -/
noncomputable def levelOp {V : Type*} (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (ord : Finset (Fin w) → ℕ → Fin w) (j : ℕ) (Y : Finset (Fin w) → Table w W) (v : V) :
    Finset (Fin w) → Table w W :=
  open Classical in fun X =>
    if InLevel j X then
      if j = 1 then trueTable (Mh v) X
      else pivotOp (Mh v) (ord X) (2 ^ (j - 1) - 1) Y
    else 0

end CatalyticNC2


