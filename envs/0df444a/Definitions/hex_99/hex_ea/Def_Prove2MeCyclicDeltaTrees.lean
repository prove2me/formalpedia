-- Prove2me | Definitions.hex_99.hex_ea.Def_Prove2MeCyclicDeltaTrees
-- name    : Prove2MeCyclicDeltaTrees
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:02:02.100142+00:00
-- url     : https://prove2.me/theorems/99ea6f96-7fc4-5433-931c-da3ccc44fcfe
-- title:
--   Bernardi–Morales fixed-map tree count for the cyclic delta process — definitions
-- statement:
--   The vertex order is cyclic with the last vertex as root. Membership in S produces a self-loop. A vertex outside S moves to the next vertex outside S by a positive cyclic step, possibly itself after one turn.
-- source:
--   Bernardi and Morales, Some probabilistic trees with algebraic roots, Conjecture 27, https://doi.org/10.37236/4954

import Mathlib

namespace Prove2MeCyclicDeltaTrees

def lift {k : ℕ} (i : Fin (k-1)) : Fin k := ⟨i.val, by omega⟩

def cycle {k : ℕ} (i : Fin k) (step : ℕ) : Fin k :=
  ⟨(i.val+step)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def delta {k : ℕ} (i : Fin k) (S : Finset (Fin k)) : Fin k :=
  if i ∈ S then i
  else cycle i (sInf {t : ℕ | 0 < t ∧ t ≤ k ∧ cycle i t ∉ S})

def HasProfile {k r : ℕ} (p : Fin k → ℕ) (S : Fin r → Finset (Fin k)) : Prop :=
  (∀ l, S l ≠ Finset.univ) ∧
  ∀ i, (Finset.univ.filter (fun l => i ∈ S l)).card = p i

noncomputable def parent {k r : ℕ} (S : Fin r → Finset (Fin k))
    (f : Fin (k-1) → Fin r) (i : Fin k) : Fin k :=
  if h : i.val < k-1 then delta i (S (f ⟨i.val,h⟩)) else i

def HasRootedTree {k r : ℕ} (S : Fin r → Finset (Fin k)) (f : Fin (k-1) → Fin r) : Prop :=
  ∀ i : Fin k, ∃ t : ℕ, ((parent S f)^[t] i).val = k-1

noncomputable def profileCount {k : ℕ} (p : Fin k → ℕ) (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Fin r → Finset (Fin k) => HasProfile p S)).card

noncomputable def treeCount {k r : ℕ} (p : Fin k → ℕ) (f : Fin (k-1) → Fin r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Fin r → Finset (Fin k) =>
    HasProfile p S ∧ HasRootedTree S f)).card

end Prove2MeCyclicDeltaTrees


