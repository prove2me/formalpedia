-- Prove2me | Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier
-- name    : AirrOpenFranklFrontier
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-14T06:20:54.272829+00:00
-- url     : https://prove2.me/theorems/ace8566a-c5e2-5992-a8c7-68f71b35c2eb
-- title:
--   Finite Union-Closed Set Families and Element Frequencies on $\mathrm{Fin}\, n$
-- statement:
--   Standalone Lean 4.33.1 definitions of finite union-closed families `UCFamily n` (duplicate-free lists of indicator functions `Fin n -> Bool`, closed under pairwise union, with at least one nonempty set), singleton/pair set predicates, and exact element frequency `freq F i`.
--
--   **Formalization Note** Open-frontier challenge extending AIRR.SCIENCE record [`ARR-2026-4Z5PJW5A438FPRNP`](https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/) (DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-4Z5PJW5A438FPRNP, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ (definitions)

namespace AirrOpenFranklFrontier

/-- A subset of the ground set Fin n represented as an indicator function. -/
abbrev Subset (n : Nat) := Fin n → Bool

def subsetUnion {n : Nat} (A B : Subset n) : Subset n :=
  fun i => A i || B i

def isSingleton {n : Nat} (i : Fin n) (A : Subset n) : Prop :=
  A i = true ∧ ∀ j : Fin n, j ≠ i → A j = false

def isPairSet {n : Nat} (i j : Fin n) (A : Subset n) : Prop :=
  i ≠ j ∧ A i = true ∧ A j = true ∧ ∀ k : Fin n, k ≠ i → k ≠ j → A k = false

/-- A finite union-closed family of distinct subsets of Fin n containing at least one nonempty set. -/
structure UCFamily (n : Nat) where
  sets : List (Subset n)
  nodup : sets.Nodup
  union_closed : ∀ A ∈ sets, ∀ B ∈ sets, subsetUnion A B ∈ sets
  has_nonempty : ∃ A ∈ sets, ∃ i : Fin n, A i = true

/-- Number of sets in F containing element i. -/
def freq {n : Nat} (F : UCFamily n) (i : Fin n) : Nat :=
  (F.sets.filter fun A => A i).length

end AirrOpenFranklFrontier


