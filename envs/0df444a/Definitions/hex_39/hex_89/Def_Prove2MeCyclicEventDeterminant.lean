-- Prove2me | Definitions.hex_39.hex_89.Def_Prove2MeCyclicEventDeterminant
-- name    : Prove2MeCyclicEventDeterminant
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:02:22.92318+00:00
-- url     : https://prove2.me/theorems/3989c8e2-4362-56e0-bb57-f8f9eb079ab8
-- title:
--   Bernardi–Morales cyclic event determinant factorization — definitions
-- statement:
--   The cyclic interval is open at its first endpoint and closed at its second. It is empty for equal endpoints. Ordinary, modified and root rows use I, the preceding-row version of J, and all ones respectively. The left sum includes full subsets.
-- source:
--   Bernardi and Morales, Some probabilistic trees with algebraic roots, Conjecture 28, https://doi.org/10.37236/4954

import Mathlib

namespace Prove2MeCyclicEventDeterminant

def lift {k : ℕ} (i : Fin (k-1)) : Fin k := ⟨i.val, by omega⟩

def cycle {k : ℕ} (i : Fin k) (step : ℕ) : Fin k :=
  ⟨(i.val+step)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def CyclicInterval {k : ℕ} (a b t : Fin k) : Prop :=
  let step := (t.val+k-a.val)%k
  0 < step ∧ step ≤ (b.val+k-a.val)%k

noncomputable def I {k : ℕ} (S : Finset (Fin k)) (a b : Fin k) : ℤ := by
  classical
  exact if ∀ t, CyclicInterval a b t → t ∈ S then 1 else 0

noncomputable def J {k : ℕ} (S : Finset (Fin k)) (a b : Fin k) : ℤ :=
  if a = b then (if S = Finset.univ then 1 else 0) else I S a b

noncomputable def eventMatrix {k r : ℕ} (S : Fin r → Finset (Fin k))
    (f : Fin (k-1) → Fin r) (D : Finset (Fin (k-1))) :
    Matrix (Fin k) (Fin k) ℤ :=
  fun i j => if h : i.val < k-1 then
    let t : Fin (k-1) := ⟨i.val,h⟩
    let sub := S (f t)
    if t ∈ D then J sub (cycle i (k-1)) j else I sub i j
  else 1

noncomputable def totalWeight {k r : ℕ} (f : Fin (k-1) → Fin r) (D : Finset (Fin (k-1)))
    (x : Fin k → ℤ) : ℤ :=
  ∑ S : Fin r → Finset (Fin k),
    (∏ l : Fin r, ∏ j ∈ S l, x j) * (eventMatrix S f D).det

def subsetFactor {k : ℕ} (x : Fin k → ℤ) : ℤ :=
  (∏ i : Fin k, (1+x i)) - (∏ i : Fin k, x i)

end Prove2MeCyclicEventDeterminant


