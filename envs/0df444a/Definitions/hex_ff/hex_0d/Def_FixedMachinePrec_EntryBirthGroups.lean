-- Prove2me | Definitions.hex_ff.hex_0d.Def_FixedMachinePrec_EntryBirthGroups
-- name    : FixedMachinePrec_EntryBirthGroups
-- status  : Definition
-- author  : @kj
-- created : 2026-12-04T08:36:30.414675+00:00
-- url     : https://prove2.me/theorems/ff0dd927-8c7b-5e84-b954-8eecb2c35af9
-- title:
--   Entry blocks with preserved birth-group identities
-- statement:
--   A birth group is stored as a list of global qualifier entries. Its qualifier set is the union of those entries. Groups are pruned by whether that union meets the child.
--
--   A switch replaces the old list by one birth group with at most two entries. A carry update retains one block per old birth group, permitting deletion of entries and restriction of their job sets without splitting the group. Each retained block has no more entries than its original block, its qualifier union is a subset of its original union, and its qualifier union is upward closed. One singleton injection is appended and groups missing the child are pruned. The parent envelope and fresh-injection disjointness conditions agree with the previously published birth-group update system.
--
--   **Formalization Note** This is bookkeeping for the group-counting lemma, not an assertion that the full hierarchy exists. It preserves actual entry counts together with birth-group unions, so the two counting arguments can be applied along the same finite update path.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem.

import Definitions.hex_5d.hex_c4.Def_FixedMachinePrec_BirthGroups

namespace FixedMachinePrec

def EntryGroupStep {α : Type*} (old next : List (List α)) : Prop :=
  (∃ pair : List α, pair.length ≤ 2 ∧ next.Sublist [pair]) ∨
  ∃ retained : List (List α), ∃ fresh : List α,
    List.Forall₂ (fun B A => B.length ≤ A.length) retained old ∧
    fresh.length ≤ 1 ∧ next.Sublist (retained ++ [fresh])

def entryUnion {N : ℕ} (entries : List (Finset (Fin N))) : Finset (Fin N) :=
  entries.foldr (· ∪ ·) ∅

def pruneEntryGroups {N : ℕ} (V : Finset (Fin N))
    (groups : List (List (Finset (Fin N)))) : List (List (Finset (Fin N))) :=
  groups.filter fun B => (entryUnion B ∩ V).Nonempty

/-- Birth identities and the actual lists of entries are carried together.
Entry deletion/restriction is already included in retained blocks. Keeping one
position per old birth group until final pruning prevents group splitting. -/
inductive GroupedBirthStep {N : ℕ} (p : Fin N → Fin N → Prop) :
    (Finset (Fin N) × List (List (Finset (Fin N)))) →
    (Finset (Fin N) × List (List (Finset (Fin N)))) → Prop
  | switch (W V : Finset (Fin N)) (old : List (List (Finset (Fin N))))
      (pair : List (Finset (Fin N))) (inside : V ⊆ W) (size : pair.length ≤ 2)
      (up : BirthGroupUpset p (entryUnion pair)) :
      GroupedBirthStep p (W,old) (V,pruneEntryGroups V [pair])
  | carry (W V P J : Finset (Fin N))
      (old retained : List (List (Finset (Fin N)))) (inside : V ⊆ W)
      (refines : List.Forall₂ (fun B A => B.length ≤ A.length ∧
        entryUnion B ⊆ entryUnion A ∧ BirthGroupUpset p (entryUnion B)) retained old)
      (cover : ∀ B ∈ old, entryUnion B ∩ W ⊆ P)
      (fresh : Disjoint J P) (up : BirthGroupUpset p J) :
      GroupedBirthStep p (W,old) (V,pruneEntryGroups V (retained ++ [[J]]))


end FixedMachinePrec


