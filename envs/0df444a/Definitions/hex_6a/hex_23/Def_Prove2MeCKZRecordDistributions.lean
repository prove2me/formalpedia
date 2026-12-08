-- Prove2me | Definitions.hex_6a.hex_23.Def_Prove2MeCKZRecordDistributions
-- name    : Prove2MeCKZRecordDistributions
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:10:28.989842+00:00
-- url     : https://prove2.me/theorems/6a23f7ad-becd-548b-8cb2-4f0053eadc7b
-- title:
--   The two Chen–Kitaev–Zhang separable-permutation record conjectures — definitions
-- statement:
--   Separable permutations avoid 2413 and 3142. A direct-sum decomposition has a proper nonempty initial block whose entries are the same initial set of values. Each record compares strictly with every entry on its indicated side. The counts include exactly the specified class and number of records.
-- source:
--   Chen, Kitaev and Zhang, Distributions of statistics on separable permutations, Conjectures 1 and 3, https://arxiv.org/html/2404.18517v1

import Mathlib

namespace Prove2MeCKZRecordDistributions

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Contains {m n : ℕ} (pattern : Fin m → ℕ) (p : Perm n) : Prop :=
  ∃ σ : Fin m → Fin n, StrictMono σ ∧
    ∀ i j, (p (σ i)).val < (p (σ j)).val ↔ pattern i < pattern j

inductive Record where
  | leftMax | leftMin | rightMax | rightMin

inductive Class where
  | all | reducible | irreducible

def Separable {n : ℕ} (p : Perm n) : Prop :=
  ¬ Contains ![2,4,1,3] p ∧ ¬ Contains ![3,1,4,2] p

def Reducible {n : ℕ} (p : Perm n) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ ∀ i : Fin n, i.val<k → (p i).val<k

def InClass {n : ℕ} (p : Perm n) : Class → Prop
  | .all => True
  | .reducible => Reducible p
  | .irreducible => 0 < n ∧ ¬ Reducible p

def IsRecord {n : ℕ} (p : Perm n) (i : Fin n) : Record → Prop
  | .leftMax => ∀ j < i, p j < p i
  | .leftMin => ∀ j < i, p i < p j
  | .rightMax => ∀ j > i, p j < p i
  | .rightMin => ∀ j > i, p i < p j

noncomputable def records {n : ℕ} (p : Perm n) (stat : Record) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => IsRecord p i stat)).card

noncomputable def count (n : ℕ) (stat : Record) (kind : Class) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n => Separable p ∧ InClass p kind ∧ records p stat=k)).card

end Prove2MeCKZRecordDistributions


