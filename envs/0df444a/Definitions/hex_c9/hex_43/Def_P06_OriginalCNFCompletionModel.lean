-- Prove2me | Definitions.hex_c9.hex_43.Def_P06_OriginalCNFCompletionModel
-- name    : P06_OriginalCNFCompletionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:06:19.604972+00:00
-- url     : https://prove2.me/theorems/c943873a-9adb-5f41-ae36-7d7fdff31fd9
-- title:
--   Signed original CNF completed to exact four occurrences
-- statement:
--   Original signed clauses over finitely many old variables, explicit embedding into old/fresh variables, positive padded clauses, actual combined formula occurrence counts and satisfiability, and signed fresh-covered competitors.
-- source:
--   Apply the published global fresh-covered exact-four theorem to deficits computed from a signed original formula, and prove the literal-level concatenation, occurrence counts and satisfiability equivalence.

import Definitions.hex_54.hex_24.Def_P06_GlobalExactFourModel

noncomputable section

namespace OriginalCNF

abbrev Formula (α : Type) := List (List (α × Bool))
abbrev Variable := Sum Nat Nat

def variableCount {α : Type} [BEq α] (f : Formula α) (v : α) : Nat :=
  (f.flatten.map Prod.fst).count v

def embed {n : Nat} (f : Formula (Fin n)) : Formula Variable :=
  f.map fun c => c.map fun l => (Sum.inl l.1.val, l.2)

def positive (cs : SmallFresh.Family) : Formula Variable :=
  cs.map fun c => c.map fun v => (v, true)

def complete {n : Nat} (f : Formula (Fin n)) (cs : SmallFresh.Family) : Formula Variable :=
  embed f ++ positive cs

def origCount {n : Nat} (f : Formula (Fin n)) (i : Fin n) : Nat :=
  variableCount (embed f) (Sum.inl i.val)

def deficits {n : Nat} (f : Formula (Fin n)) : List Nat :=
  List.ofFn fun i : Fin n => 4 - origCount f i

def Satisfies {α : Type} (f : Formula α) (a : α → Bool) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

def EraseSigns (f : Formula Variable) : SmallFresh.Family :=
  f.map fun c => c.map Prod.fst

def SignedCompetitor {n : Nat} (f : Formula (Fin n)) (g : Nat)
    (cs : Formula Variable) : Prop :=
  SmallFresh.ProfileFamily (deficits f) g cs.length (EraseSigns cs) ∧
  SmallFresh.FreshCovered g (EraseSigns cs)

def CompletionStatement : Prop :=
  ∀ (n : Nat) (f : Formula (Fin n)),
    (∀ i, origCount f i ≤ 4) →
    let d := deficits f
    let g := SmallFresh.fullMinimum d
    ∃ cs : SmallFresh.Family,
      (∀ c ∈ cs, c.length = 3 ∧ c.Nodup) ∧ SmallFresh.FreshCovered g cs ∧
      (∀ i : Fin n, variableCount (complete f cs) (Sum.inl i.val) = 4) ∧
      (∀ j, variableCount (complete f cs) (Sum.inr j) = if j < g then 4 else 0) ∧
      ((∃ a, Satisfies f a) ↔ ∃ a, Satisfies (complete f cs) a) ∧
      SmallFresh.IPSInvariant g cs ∧
      ∀ h other, SignedCompetitor f h other → g ≤ h

end OriginalCNF


