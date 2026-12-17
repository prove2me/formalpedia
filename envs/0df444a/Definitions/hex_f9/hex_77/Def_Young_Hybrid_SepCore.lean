-- Prove2me | Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
-- name    : Young_Hybrid_SepCore
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:53:06.862796+00:00
-- url     : https://prove2.me/theorems/f9772737-7a08-5091-b1ac-3a8c29221ddb
-- title:
--   Young hybrid large sieve: SepCore definitions
-- statement:
--   Definitions for module `SepCore` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.ev`: $t \mapsto  e(v t)$ as a complex function.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepCore.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Mathlib

/-!
# The separated kernel bound (Theorem 1.5, stage E2)

A kernel `(∫ e(v (t₂ - t₁)) F(v) dv) · Σ'_d e_d \bar ρ₁ ρ₂ · Σ_{c ∈ P} f(c) \bar Λ₁ Λ₂`, where the
first factor is the separated archimedean factor (`archSep`), the sum over `d` comes from expanding
Euler factors and the inner sum is bounded by the large sieve, satisfies
`BilBound (∫|F|) (Σ' E) F_c √D₁ √D₂` (`bilBound_sep`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate FourierTransform

namespace Young.Hybrid

variable {ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- `t ↦ e(v t)` as a complex function. -/
noncomputable def ev (v t : ℝ) : ℂ := (𝐞 (inner ℝ v t) : ℂ)











end Young.Hybrid


