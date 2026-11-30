-- Prove2me | Definitions.hex_36.hex_36.Def_B66S0307
-- name    : B66S0307
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:08.577141+00:00
-- url     : https://prove2.me/theorems/3636ebff-ba9c-568c-a03f-69aca81d9b22
-- title:
--   Finite moment laws and event components
-- statement:
--   Nonnegative probability weights on a finite set of real nodes, equal raw moments, attainable event masses, and interval connectivity in the real line.
-- source:
--   Formalized research result, inventory entry S03-07.

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Convex.Basic

noncomputable section
open scoped BigOperators

namespace MomentClusters

/-- A finite probability law on a finite set of allowed nodes. -/
structure Law (n : ℕ) where
  mass : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def support {n : ℕ} (p : Law n) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < p.mass i

def eventMass {n : ℕ} (p : Law n) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, p.mass i


/-- The pointwise convex combination of two finite laws. -/
def mix {n : ℕ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : Law n) : Law n where
  mass i := t * p.mass i + (1 - t) * q.mass i
  nonnegative i := add_nonneg (mul_nonneg ht0 (p.nonnegative i))
    (mul_nonneg (sub_nonneg.mpr ht1) (q.nonnegative i))
  total := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [p.total, q.total]
    ring

/-- Two laws with the same moments of orders zero through `r`. -/
def SameMoments {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (p q : Law n) : Prop :=
  ∀ k : Fin (r+1), (∑ i, p.mass i * x i ^ (k : ℕ)) =
    ∑ i, q.mass i * x i ^ (k : ℕ)

/-- A fixed event's probability under a law with prescribed moments. -/
def attainableEventMasses {n : ℕ} (r : ℕ) (x : Fin n → ℝ)
    (p : Law n) (A : Finset (Fin n)) : Set ℝ :=
  {z | ∃ q : Law n, SameMoments r x p q ∧ eventMass q A = z}

/-- The full set of event probabilities, allowing both the law and event to vary. -/
def eventProbabilitySet {n : ℕ} (r : ℕ) (x : Fin n → ℝ) (p : Law n) : Set ℝ :=
  {z | ∃ q : Law n, SameMoments r x p q ∧
    ∃ A : Finset (Fin n), eventMass q A = z}

/-- An interval component is detected by the entire segment between two
    members remaining in the set. This is equivalent to connectedness in ℝ. -/
def joined (S : Set ℝ) (a b : ℝ) : Prop :=
  Set.Icc (min a b) (max a b) ⊆ S

def componentAtMost (S : Set ℝ) (k : ℕ) : Prop :=
  ∃ A : Finset ℝ, ↑A ⊆ S ∧ A.card≤k ∧
    ∀ z∈S, ∃ a∈A, joined S z a

/-- Distinct witnesses are in distinct, non-singleton interval components. -/
def separatedComponents (S : Set ℝ) (k : ℕ) : Prop :=
  ∃ A : Finset ℝ, A.card=k ∧ ↑A ⊆ S ∧
    (∀ a∈A, ∀ b∈A, a≠b → ¬joined S a b) ∧
    (∀ a∈A, ∃ b, a≠b ∧ joined S a b)

def momentNull {n : ℕ} (r : ℕ) (x : Fin n→ℝ) (v : Fin n→ℝ) : Prop :=
  ∀ k : Fin (r+1), (∑ i,v i*x i^(k:ℕ))=0

end MomentClusters


