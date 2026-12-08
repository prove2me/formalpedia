-- Prove2me | Definitions.hex_84.hex_70.Def_Prove2MeAlmironMoyanoWilfThreshold
-- name    : Prove2MeAlmironMoyanoWilfThreshold
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:58:33.193361+00:00
-- url     : https://prove2.me/theorems/84709151-0293-5120-b83f-46e3739495fe
-- title:
--   Sharp uniform Wilf thresholds for normalized numerical-semigroup modules — definitions
-- statement:
--   A numerical semigroup contains zero, is closed under addition, and contains every sufficiently large integer. The conductor is the first start of a full tail, the multiplicity is the least positive element, and the left count counts elements strictly below the conductor. The Wilf value at k is k times the left count minus the conductor. A normalized module contains zero and is closed under addition by the semigroup. A minimal generator cannot be obtained by adding a positive semigroup element to a smaller module element. Zero is counted as a generator.
-- source:
--   Almirón–Moyano-Fernández, Question 4.13, https://arxiv.org/html/2012.01358v3#S4.SS2

import Mathlib

namespace Prove2MeAlmironMoyanoWilfThreshold

def Tail (S : Set ℕ) (c : ℕ) : Prop := ∀ n : ℕ, c ≤ n → n ∈ S

def Semigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧ ∃ c : ℕ, Tail S c

noncomputable def conductor (S : Set ℕ) : ℕ := sInf {c | Tail S c}
noncomputable def multiplicity (S : Set ℕ) : ℕ := sInf {m | 0 < m ∧ m ∈ S}
noncomputable def leftCount (S : Set ℕ) : ℕ := Set.ncard (S ∩ Set.Iio (conductor S))

noncomputable def wilfValue (S : Set ℕ) (k : ℕ) : ℤ :=
  (k : ℤ)*(leftCount S : ℤ)-(conductor S : ℤ)

def GapModule (S : Set ℕ) (g : ℕ) : Set ℕ := S ∪ {x | ∃ s ∈ S, x=g+s}

def ModuleFor (S D : Set ℕ) : Prop :=
  0 ∈ D ∧ ∀ d ∈ D, ∀ s ∈ S, d+s ∈ D

noncomputable def generators (S D : Set ℕ) : ℕ :=
  Set.ncard {d | d ∈ D ∧ ¬ ∃ e ∈ D, e < d ∧ d-e ∈ S}

end Prove2MeAlmironMoyanoWilfThreshold


