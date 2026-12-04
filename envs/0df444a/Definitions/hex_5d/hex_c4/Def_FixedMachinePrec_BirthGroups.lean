-- Prove2me | Definitions.hex_5d.hex_c4.Def_FixedMachinePrec_BirthGroups
-- name    : FixedMachinePrec_BirthGroups
-- status  : Definition
-- author  : @kj
-- created : 2026-12-03T15:27:09.783101+00:00
-- url     : https://prove2.me/theorems/5dc47e7c-52d3-51e4-b1e9-ffff536af791
-- title:
--   Birth groups and carry, injection, and switch updates
-- statement:
--   A birth group consists of the retained entries created at one root, switch, or injection. It is represented by their union; a switch pair therefore counts as one group even when its entries overlap.
--
--   A refinement retains one upward-closed subset of each old group; empty subsets represent deleted groups. A same-direction update appends a fresh upward-closed injection and prunes groups that do not meet the child. Old qualifiers in the parent lie in a set $P$, and the injection is disjoint from $P$. A switch discards the old list and starts one new group. In both cases the child is a subset of the parent.
--
--   **Formalization Note** This is an abstraction for proving group separation, not a definition of the full annotated hierarchy. It records non-splitting retention and upward closure explicitly; the concrete suffix-and-injection theorem supplies these conditions for a same-direction update.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem.

import Mathlib

namespace FixedMachinePrec

/-- A birth group is represented by the union of its retained entries. A switch pair
is one group, so overlap between the two entries of that pair is allowed. -/
def BirthGroupUpset {N : ℕ} (p : Fin N → Fin N → Prop) (B : Finset (Fin N)) : Prop :=
  ∀ x ∈ B, ∀ y, p x y → y ∈ B

/-- Retention cannot split a birth group or introduce memberships. Empty retained
sets encode deleted groups; pruning removes them if they do not meet the child.
The upset clause records the effect of suffix carrying and rank restriction. -/
def BirthGroupRefinement {N : ℕ} (p : Fin N → Fin N → Prop)
    (retained old : List (Finset (Fin N))) : Prop :=
  List.Forall₂ (fun B A => B ⊆ A ∧ BirthGroupUpset p B) retained old

/-- Keep exactly the birth groups with a retained entry meeting the child. -/
def pruneBirthGroups {N : ℕ} (V : Finset (Fin N))
    (groups : List (Finset (Fin N))) : List (Finset (Fin N)) :=
  groups.filter fun B => (B ∩ V).Nonempty

/-- Abstraction of a genuine list update in Jansen's manuscript, §7.4 and the
proof of the lemma `str:groups`. `switch` discards the old list and starts one
birth group. `carry` refines old groups without splitting them, appends the fresh
injection, and prunes. On the whole parent domain, old qualifiers lie in `P`
and the injection is disjoint from `P`. These are supplied by (I1) and the
injection formula `D_a \\ P_b`, respectively. -/
inductive BirthGroupStep {N : ℕ} (p : Fin N → Fin N → Prop) :
    (Finset (Fin N) × List (Finset (Fin N))) →
    (Finset (Fin N) × List (Finset (Fin N))) → Prop
  | switch (W V J : Finset (Fin N)) (old : List (Finset (Fin N)))
      (inside : V ⊆ W) (up : BirthGroupUpset p J) :
      BirthGroupStep p (W, old) (V, pruneBirthGroups V [J])
  | carry (W V P J : Finset (Fin N)) (old retained : List (Finset (Fin N)))
      (inside : V ⊆ W) (refines : BirthGroupRefinement p retained old)
      (cover : ∀ B ∈ old, B ∩ W ⊆ P) (apart : Disjoint J P)
      (up : BirthGroupUpset p J) :
      BirthGroupStep p (W, old) (V, pruneBirthGroups V (retained ++ [J]))

end FixedMachinePrec


