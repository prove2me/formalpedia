-- Prove2me | Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
-- name    : SpectralPVM_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:50:18.096724+00:00
-- url     : https://prove2.me/theorems/6f4d8301-ce2f-55c5-b92a-65ece9d2609d
-- title:
--   Normalized projection-valued spectral representation
-- statement:
--   A normalized PVM with strong countable additivity, scalar spectral measures, the semigroup/Laplace identity, nonvacuum projection, and the dense-family predicate. A desired spectral gap is not assumed.
-- source:
--   Direct development, results/yang-mills-spectral/DenseDiagonal.lean (source SHA-256 622bab548562977381ca4f452560fea7462412cf736525650af7535b4bef91e8), with semantic checks and an inhabited singleton PVM instance.

import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs

/-!
# Dense diagonal spectral gaps over a normalized PVM

A `Data H` is a projection-valued spectral representation on a complex Hilbert
space. The projection-valued measure is normalized, strongly countably additive,
self-adjoint and idempotent. Each vector has a finite nonnegative scalar
spectral measure, with the usual support-to-subspace identification. The bounded
semigroup diagonal is identified with the finite-measure Laplace transform.

No spectral gap, desired low-energy conclusion, or completeness of the Hilbert
space is assumed. The existence theorem producing such a representation from an
unbounded self-adjoint `LinearPMap` is a separate dependency.
-/

namespace YangMills.SpectralAudit.PVM

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable section

/-- The standard spectral data used by the dense diagonal theorem. -/
structure Data (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  E : Set ℝ → H →L[ℂ] H
  S : ℝ → H →L[ℂ] H
  μ : H → Measure ℝ
  E_empty : E ∅ = 0
  E_univ : E Set.univ = 1
  E_inter : ∀ s t, E (s ∩ t) = (E s).comp (E t)
  E_union_disjoint : ∀ {s t}, Disjoint s t → E (s ∪ t) = E s + E t
  E_iUnion_strong : ∀ (u : ℕ → Set ℝ),
    (∀ m n, m ≠ n → Disjoint (u m) (u n)) →
      ∀ x, HasSum (fun n => E (u n) x) (E (⋃ n, u n) x)
  E_adjoint : ∀ s x y, inner ℂ (E s x) y = inner ℂ x (E s y)
  E_idem_apply : ∀ s x, E s (E s x) = E s x
  μ_finite : ∀ x, IsFiniteMeasure (μ x)
  μ_support : ∀ x, μ x (Iio 0) = 0
  annihilates_iff : ∀ s x, E s x = 0 ↔ μ x s = 0
  correlation : ∀ x t, 0 ≤ t →
    inner ℂ x (S t x) = (diagonalLaplace (μ x) t : ℂ)

/-- Projection onto the strictly positive-energy sector. -/
def Data.nonvacuum (D : Data H) : H →L[ℂ] H := D.E (Ioi 0)

/-- Absence of the entire low-energy interval. -/
def GapAt (D : Data H) (m : ℝ) : Prop := D.E (Ioo 0 m) = 0

/-- Real nonnegative diagonal of the bounded semigroup. -/
def Data.cor (D : Data H) (x : H) (t : ℝ) : ℝ := (inner ℂ x (D.S t x)).re





/-- A test family is dense after projection into the nonvacuum sector. Its
closure condition is stated directly in the Hilbert space, avoiding any
assumption that the projection is surjective. -/
def DenseTestFamily (D : Data H) (𝒟 : Set H) : Prop :=
  (↑(LinearMap.range D.nonvacuum.toLinearMap) : Set H) ⊆ closure (D.nonvacuum '' 𝒟)



























end

end YangMills.SpectralAudit.PVM


