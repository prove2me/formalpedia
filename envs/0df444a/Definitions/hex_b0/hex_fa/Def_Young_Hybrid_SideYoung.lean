-- Prove2me | Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
-- name    : Young_Hybrid_SideYoung
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:52:41.144964+00:00
-- url     : https://prove2.me/theorems/b0fae53f-b99f-5e56-9e7c-3c0dc5271a9c
-- title:
--   Young hybrid large sieve: SideYoung definitions
-- statement:
--   Definitions for module `SideYoung` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.famSet`: The family $(q, \chi , \theta )$, $q \in  Qs$, $\chi $ primitive mod $q$, $\theta $ mod $\ell $, as a finset.
--   - `Young.Hybrid.lamShift`: The shifted Young kernel.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SideYoung.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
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
# The side large sieve from Young's norm (Theorem 1.5, stage E2)

`sideSieve_of_dualBound`: the dual form of `Δ(R, ℓ, U, N) ≤ D` (`DualBound`) is a `SideSieve` for
the family `(q, χ, θ)` (`famSet`) with kernel `λ_{χθ, t - c₀}` and coefficients supported in
`c₀ + dyadic U`. `SideSieve.comp` moves a side sieve along an injective map of indices, and
`SideSieve.mono` passes to fewer dual points.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι' : Type*}

/-- The family `(q, χ, θ)`, `q ∈ Qs`, `χ` primitive mod `q`, `θ` mod `ℓ`, as a finset. -/
noncomputable def famSet (Qs : Finset ℕ) (ℓ : ℕ) :
    Finset (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ ℓ) := by
  classical
  exact Qs.sigma fun q ↦ (univ.filter fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) ×ˢ univ



/-- The shifted Young kernel. -/
noncomputable def lamShift (ℓ : ℕ) (c₀ : ℝ) :
    (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ ℓ) → ℝ → ℕ × ℕ → ℂ :=
  fun x t p ↦ lam x.2.1 x.2.2 (t - c₀) p















end Young.Hybrid


