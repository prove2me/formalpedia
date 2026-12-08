-- Prove2me | Definitions.hex_8d.hex_ca.Def_Prove2MeAlmironMoyanoWilfGap
-- name    : Prove2MeAlmironMoyanoWilfGap
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:58:12.797173+00:00
-- url     : https://prove2.me/theorems/8dcad3fb-12d7-5250-be43-c5e5e88e2cc5
-- title:
--   Gap-module Wilf values can all be negative at semigroup threshold two — definitions
-- statement:
--   A numerical semigroup contains zero, is closed under addition, and contains every sufficiently large integer. The conductor is the first start of a full tail, the multiplicity is the least positive element, and the left count counts elements strictly below the conductor. The Wilf value at k is k times the left count minus the conductor. The gap module joins the semigroup and one additive translate by a gap.
-- source:
--   Almirón–Moyano-Fernández, Question 4.8, https://arxiv.org/html/2012.01358v3#S4.SS1

import Mathlib

namespace Prove2MeAlmironMoyanoWilfGap

def Tail (S : Set ℕ) (c : ℕ) : Prop := ∀ n : ℕ, c ≤ n → n ∈ S

def Semigroup (S : Set ℕ) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a+b ∈ S) ∧ ∃ c : ℕ, Tail S c

noncomputable def conductor (S : Set ℕ) : ℕ := sInf {c | Tail S c}
noncomputable def multiplicity (S : Set ℕ) : ℕ := sInf {m | 0 < m ∧ m ∈ S}
noncomputable def leftCount (S : Set ℕ) : ℕ := Set.ncard (S ∩ Set.Iio (conductor S))

noncomputable def wilfValue (S : Set ℕ) (k : ℕ) : ℤ :=
  (k : ℤ)*(leftCount S : ℤ)-(conductor S : ℤ)

def GapModule (S : Set ℕ) (g : ℕ) : Set ℕ := S ∪ {x | ∃ s ∈ S, x=g+s}

def T (m : ℕ) : Set ℕ := {0} ∪ Set.Icc m (2*m-2) ∪ Set.Ici (2*m)

end Prove2MeAlmironMoyanoWilfGap


