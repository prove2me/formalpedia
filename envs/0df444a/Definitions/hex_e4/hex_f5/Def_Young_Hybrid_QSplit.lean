-- Prove2me | Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
-- name    : Young_Hybrid_QSplit
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:45:08.50172+00:00
-- url     : https://prove2.me/theorems/e4f54cbb-5234-57a0-bd9d-bc5e92a2095b
-- title:
--   Young hybrid large sieve: QSplit definitions
-- statement:
--   Definitions for module `QSplit` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.fpart`: The part of $n$ made of the primes satisfying $S$.
--   - `Young.Hybrid.qO`: $q_1'$: the primes of $q_1$ not dividing $q_2$.
--   - `Young.Hybrid.qP`: $q_1⁺$: the primes with $0 < v_2 < v_1$.
--   - `Young.Hybrid.qM`: $q_1⁻$: the primes with $v_1 < v_2$.
--   - `Young.Hybrid.qR`: $r$: the primes with $v_1 = v_2$.
--   - `Young.Hybrid.outer`: The outer tuple $(q_1⁺, q_1⁻, q_2⁺, q_2⁻, r)$.
--   - `Young.Hybrid.oX₁`: $X_1 = q_1⁺ q_1⁻ r$.
--   - `Young.Hybrid.oX₂`: $X_2 = q_2⁺ q_2⁻ r$.
--   - `Young.Hybrid.validInner`: The admissible inner pairs $(a, b)$ over an outer tuple $o$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# The local splitting of a pair of moduli (Theorem 1.5, stage C: Definition 4.10)

For `q₁, q₂ ≥ 1` and a prime `p` write `v₁ = v_p(q₁)`, `v₂ = v_p(q₂)`. Definition 4.10 splits
`q₁ = q₁' q₁⁺ q₁⁻ r` by the local type of each prime of `q₁`:

* `q₁'` (`qO q₁ q₂`): the primes with `v₂ = 0`;
* `q₁⁺` (`qP q₁ q₂`): the primes with `0 < v₂ < v₁`;
* `q₁⁻` (`qM q₁ q₂`): the primes with `v₁ < v₂`;
* `r` (`qR q₁ q₂`): the primes with `v₁ = v₂`,

and symmetrically for `q₂`. The *outer tuple* is `(q₁⁺, q₁⁻, q₂⁺, q₂⁻, r)`; with
`X₁ = q₁⁺ q₁⁻ r` and `X₂ = q₂⁺ q₂⁻ r` we have `qᵢ = qᵢ' Xᵢ`.

The main result `sum_pairs_split` re-indexes a double sum over `(q₁, q₂)` as a sum over outer
tuples `o` and over pairs `(a, b)` with `(a, X₁X₂) = (b, X₁X₂) = (a, b) = 1`, via
`(q₁, q₂) = (a X₁, b X₂)`. The only coupling between `a` and `b` left is `(a, b) = 1`.
-/

open Finset

namespace Young.Hybrid

/-- The part of `n` made of the primes satisfying `S`. -/
noncomputable def fpart (n : ℕ) (S : ℕ → Prop) : ℕ :=
  open scoped Classical in (n.factorization.filter S).prod (· ^ ·)







/-- `q₁'`: the primes of `q₁` not dividing `q₂`. -/
noncomputable def qO (q₁ q₂ : ℕ) : ℕ := fpart q₁ fun p ↦ q₂.factorization p = 0
/-- `q₁⁺`: the primes with `0 < v₂ < v₁`. -/
noncomputable def qP (q₁ q₂ : ℕ) : ℕ :=
  fpart q₁ fun p ↦ 0 < q₂.factorization p ∧ q₂.factorization p < q₁.factorization p
/-- `q₁⁻`: the primes with `v₁ < v₂`. -/
noncomputable def qM (q₁ q₂ : ℕ) : ℕ := fpart q₁ fun p ↦ q₁.factorization p < q₂.factorization p
/-- `r`: the primes with `v₁ = v₂`. -/
noncomputable def qR (q₁ q₂ : ℕ) : ℕ := fpart q₁ fun p ↦ q₁.factorization p = q₂.factorization p

/-- The outer tuple `(q₁⁺, q₁⁻, q₂⁺, q₂⁻, r)`. -/
noncomputable def outer (q₁ q₂ : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (qP q₁ q₂, qM q₁ q₂, qP q₂ q₁, qM q₂ q₁, qR q₁ q₂)

/-- `X₁ = q₁⁺ q₁⁻ r`. -/
def oX₁ (o : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := o.1 * o.2.1 * o.2.2.2.2
/-- `X₂ = q₂⁺ q₂⁻ r`. -/
def oX₂ (o : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ := o.2.2.1 * o.2.2.2.1 * o.2.2.2.2

section valuations

variable {q₁ q₂ : ℕ} (p : ℕ)






end valuations


























/-- The admissible inner pairs `(a, b)` over an outer tuple `o`. -/
def validInner (A B : Finset ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 * oX₁ o ∈ A ∧ x.2 * oX₂ o ∈ B ∧ Nat.Coprime x.1 (oX₁ o * oX₂ o) ∧
    Nat.Coprime x.2 (oX₁ o * oX₂ o) ∧ Nat.Coprime x.1 x.2



end Young.Hybrid


