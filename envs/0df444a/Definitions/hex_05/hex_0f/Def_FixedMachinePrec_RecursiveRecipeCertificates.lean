-- Prove2me | Definitions.hex_05.hex_0f.Def_FixedMachinePrec_RecursiveRecipeCertificates
-- name    : FixedMachinePrec_RecursiveRecipeCertificates
-- status  : Definition
-- author  : @kj
-- created : 2026-12-04T14:19:35.73587+00:00
-- url     : https://prove2.me/theorems/050f8861-b31c-51f0-b9c3-c6f80f5755fd
-- title:
--   Frozen-history recipes for finite coherent carry phases
-- statement:
--   A recipe stores a frozen Boolean base formula and an optional current outer rank suffix. Carrying can increase that outer threshold, delete entries, and append an injection, while rank conditions inside the historical base remain frozen. Entries retain their birth-group blocks: an initial switch block has at most two entries and later injection blocks are singletons. The syntactic shape records the exceptional historical head budget and the smaller later budgets. A concrete update performs the same suffix selection, entry restriction, entry pruning and group pruning as the semantic update. A coherent step couples this update to nested domains, global upset conditions, a parent envelope covering old qualifiers, and disjointness of the fresh injection from that envelope. These are local transition definitions; they do not assert that a full recursive scheduling forest exists.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4, paragraphs Birth groups and Exact global forms after the reversal; lemma str:budget, Exact qualifier entries and Exact global qualifier unions. Auxiliary formalization of finite carry phases, not a hierarchy-existence assertion.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_ff.hex_0d.Def_FixedMachinePrec_EntryBirthGroups

namespace FixedMachinePrec

abbrev RankedEntryRecipe (N : ℕ) := Formula N × Option ℕ

def recipeFormula {N : ℕ} (e : RankedEntryRecipe N) : Formula N :=
  match e.2 with
  | none => e.1
  | some h => .inter e.1 (.atom (.rankSuffix h))

def restrictRecipe {N : ℕ} (h : ℕ) (e : RankedEntryRecipe N) : RankedEntryRecipe N :=
  (e.1, some (match e.2 with | none => h | some old => max old h))

def RecipeShape {N : ℕ} (m : ℕ) (entries : List (RankedEntryRecipe N)) : Prop :=
  (∀ e ∈ entries, e.1.leaves ≤ m+2) ∧
  entries.Pairwise (fun _ e => e.1.leaves ≤ 2 ∧ e.2 = none)

def RecipeStep {N : ℕ} (m : ℕ) (old next : List (RankedEntryRecipe N)) : Prop :=
  ∃ (i h : ℕ) (fresh : Formula N) (keep : RankedEntryRecipe N → Bool),
    (1 ≤ h ∧ h ≤ N+1) ∧ fresh.Valid m ∧ fresh.leaves ≤ 2 ∧
    next = (((old.drop i).modifyHead (restrictRecipe h)) ++ [(fresh,none)]).filter keep

def GoodRecipeGroup {N : ℕ} (m : ℕ) (B : List (RankedEntryRecipe N)) : Prop :=
  B.length ≤ 2 ∧ (∀ e ∈ B, e.1.leaves ≤ m+2) ∧
    B.Pairwise (fun _ e => e.1.leaves ≤ 1 ∧ e.2 = none)

def SimpleRecipeGroup {N : ℕ} (B : List (RankedEntryRecipe N)) : Prop :=
  B.length ≤ 1 ∧ ∀ e ∈ B, e.1.leaves ≤ 2 ∧ e.2 = none

def GroupedRecipeShape {N : ℕ} (m : ℕ) (groups : List (List (RankedEntryRecipe N))) : Prop :=
  (∀ B ∈ groups, GoodRecipeGroup m B) ∧ groups.Pairwise (fun _ B => SimpleRecipeGroup B)

def trimRecipeGroup {N : ℕ} (d h : ℕ) (B : List (RankedEntryRecipe N)) : List (RankedEntryRecipe N) :=
  (B.drop d).modifyHead (restrictRecipe h)

def GroupedRecipeStep {N : ℕ} (m : ℕ)
    (old next : List (List (RankedEntryRecipe N))) : Prop :=
  ∃ (i d h : ℕ) (fresh : Formula N) (keepEntry : RankedEntryRecipe N → Bool)
    (keepGroup : List (RankedEntryRecipe N) → Bool),
    (1 ≤ h ∧ h ≤ N+1) ∧ fresh.Valid m ∧ fresh.leaves ≤ 2 ∧
    next = (((old.drop i).modifyHead (trimRecipeGroup d h)).map
      (fun B : List (RankedEntryRecipe N) => B.filter keepEntry) ++ [[(fresh,none)]]).filter keepGroup

def groupRecipeFormula {N : ℕ} : List (RankedEntryRecipe N) → Formula N
  | [] => .atom .empty
  | [e] => recipeFormula e
  | e :: f :: rest => .union (recipeFormula e) (groupRecipeFormula (f :: rest))

def trimEntryBlock {N : ℕ} (d : ℕ) (R : Finset (Fin N))
    (B : List (Finset (Fin N))) : List (Finset (Fin N)) :=
  (B.drop d).modifyHead (· ∩ R)

def pruneEntryBlock {N : ℕ} (V : Finset (Fin N))
    (B : List (Finset (Fin N))) : List (Finset (Fin N)) :=
  B.filter fun A => (A ∩ V).Nonempty

def recipeBlockSets {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (B : List (RankedEntryRecipe N)) : List (Finset (Fin N)) :=
  B.map fun e => (recipeFormula e).eval p rank

def concreteRecipeUpdate {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (V : Finset (Fin N)) (old : List (List (RankedEntryRecipe N)))
    (i d h : ℕ) (fresh : Formula N) : List (List (RankedEntryRecipe N)) :=
  ((((old.drop i).modifyHead (trimRecipeGroup d h)).map
      (fun B : List (RankedEntryRecipe N) => B.filter fun e =>
        decide (((recipeFormula e).eval p rank ∩ V).Nonempty))) ++ [[(fresh,none)]]).filter
    (fun B => decide ((entryUnion (recipeBlockSets p rank B) ∩ V).Nonempty))

def CoherentRecipeStep {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ)
    (a b : Finset (Fin N) × List (List (RankedEntryRecipe N))) : Prop :=
  ∃ (P : Finset (Fin N)) (i d h : ℕ) (fresh : Formula N),
    (1 ≤ h ∧ h ≤ N+1) ∧ fresh.Valid m ∧ fresh.leaves ≤ 2 ∧
    b.1 ⊆ a.1 ∧ i ≤ a.2.length ∧ BirthGroupUpset p (Atom.rankSuffixSet rank h) ∧
    (∀ B ∈ a.2, ∀ e ∈ B, BirthGroupUpset p ((recipeFormula e).eval p rank)) ∧
    (∀ B ∈ a.2, entryUnion (recipeBlockSets p rank B) ∩ a.1 ⊆ P) ∧
    Disjoint (fresh.eval p rank) P ∧ BirthGroupUpset p (fresh.eval p rank) ∧
    b.2 = concreteRecipeUpdate p rank b.1 a.2 i d h fresh

end FixedMachinePrec


