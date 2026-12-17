-- Prove2me | Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
-- name    : Young_Hybrid_PrimDetect
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:44:54.198756+00:00
-- url     : https://prove2.me/theorems/40816da9-2b87-5b33-ac6c-43372cafca14
-- title:
--   Young hybrid large sieve: PrimDetect definitions
-- statement:
--   Definitions for module `PrimDetect` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.kerSet`: $K_m = {u \in  (\mathbb Z/q)ˣ : u ≡ 1 (mod m)}$.
--   - `Young.Hybrid.cPrim`: The detecting coefficients $c(u) = Σ_{d \mid  q} \mu (d) |K_{q/d}|^{-1} 1[u \in  K_{q/d}]$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PrimDetect.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Detecting primitivity (Theorem 1.5, stage C: Lemma 4.5)

For `q ≥ 1` there are coefficients `c(u)`, `u ∈ (ℤ/q)ˣ`, with `Σ_u |c(u)| ≤ τ(q)` and
`Σ_u c(u) ψ(u) = 1[ψ primitive]` for every Dirichlet character `ψ` mod `q`.

The paper's formula (4.13) sums `ψ(1 + (q/d) y)` over all `y mod d`, which is off by the
non-units among `1 + (q/d) y` (for instance `q = 2`, `ψ` trivial). We use the units version: let
`K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}` for `m ∣ q`. Then `|K_m|⁻¹ Σ_{u ∈ K_m} ψ(u) = 1[cond ψ ∣ m]`
(orthogonality on the subgroup `K_m`), and Möbius inversion over `d ∣ q` with `m = q/d` gives
`Σ_{d ∣ q} μ(d) 1[cond ψ ∣ q/d] = 1[cond ψ = q]`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



variable {q : ℕ} [NeZero q]

/-- `K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}`. -/
noncomputable def kerSet (q : ℕ) [NeZero q] (m : ℕ) : Finset (ZMod q)ˣ :=
  univ.filter fun u ↦ ((u : ZMod q).cast : ZMod m) = 1









/-- The detecting coefficients `c(u) = Σ_{d ∣ q} μ(d) |K_{q/d}|⁻¹ 1[u ∈ K_{q/d}]`. -/
noncomputable def cPrim (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : ℂ :=
  ∑ d ∈ q.divisors, (μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
    if u ∈ kerSet q (q / d) then 1 else 0





end Young.Hybrid


