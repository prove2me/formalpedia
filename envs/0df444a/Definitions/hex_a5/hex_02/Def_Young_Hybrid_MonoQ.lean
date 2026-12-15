-- Prove2me | Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
-- name    : Young_Hybrid_MonoQ
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:55.201502+00:00
-- url     : https://prove2.me/theorems/a50256ee-40e7-53bc-b516-782843c1972a
-- title:
--   Young hybrid large sieve: MonoQ definitions
-- statement:
--   Definitions for module `MonoQ` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.lamPsi`: The twisted kernel $\lambda _{(\chi \psi )\theta ,t}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoQ.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/













/-! ### Twisting by `ψ` mod `p` -/

/-- The twisted kernel `λ_{(χψ)θ,t}`. -/
noncomputable def lamPsi (Θ : ThetaSel) {p : ℕ} (ψ : DirichletCharacter ℂ p) : Kern k :=
  fun _ χ θ t x ↦ lamΘ Θ (prodChar χ ψ) θ t x













/-! ### The argument -/





end Young.Hybrid


