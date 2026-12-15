-- Prove2me | Definitions.hex_95.hex_7b.Def_Poisson_Defs
-- name    : Poisson_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-15T17:53:24.593393+00:00
-- url     : https://prove2.me/theorems/957b8f7f-8d2d-5d9c-820e-c993bb8481a8
-- title:
--   Canonical Poisson bracket and Poisson Conjecture (source verbatim)
-- statement:
--   Transplanted verbatim from the source: MvPolynomial.poissonBracket (the canonical symplectic bracket on MvPolynomial (σ ⊕ σ) R via pderiv), IsPoissonEndomorphism (a K-algebra endomorphism preserving the bracket on generators), and PoissonConjectureFor K n (PC_n: every Poisson endomorphism of P_n(K) is bijective). Over a characteristic-zero field K.
-- source:
--   https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/math.0608009/PoissonConjecture.lean

import Mathlib

namespace MvPolynomial

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The canonical Poisson bracket on `MvPolynomial (σ ⊕ σ) R`:
`{f, g} = ∑ i (∂_{x_i} f · ∂_{y_i} g - ∂_{y_i} f · ∂_{x_i} g)`, with `x_i` (resp. `y_i`)
the variable indexed by `Sum.inl i` (resp. `Sum.inr i`). -/
noncomputable def poissonBracket (f g : MvPolynomial (σ ⊕ σ) R) : MvPolynomial (σ ⊕ σ) R :=
  ∑ i : σ, (pderiv (Sum.inl i) f * pderiv (Sum.inr i) g -
    pderiv (Sum.inr i) f * pderiv (Sum.inl i) g)

end MvPolynomial

namespace PoissonConjecture

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A K-algebra endomorphism preserves the canonical Poisson bracket on generators. -/
def IsPoissonEndomorphism {n : ℕ}
    (φ : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin n) K) : Prop :=
  ∀ v w, poissonBracket (φ (X v)) (φ (X w)) = poissonBracket (X v) (X w)

variable (K) in
/-- The Poisson Conjecture in dimension n (PC_n): every Poisson endomorphism of P_n(K)
is an automorphism (bijective). -/
def PoissonConjectureFor (n : ℕ) : Prop :=
  ∀ φ : MvPolynomial (Fin n ⊕ Fin n) K →ₐ[K] MvPolynomial (Fin n ⊕ Fin n) K,
    IsPoissonEndomorphism φ → Function.Bijective φ

end PoissonConjecture


