-- Prove2me | Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
-- name    : Young_Hybrid_Bootstrap
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:29:54.799191+00:00
-- url     : https://prove2.me/theorems/d3d83f5c-c6bd-5e62-81ed-425459e0afb2
-- title:
--   Young hybrid large sieve: Bootstrap definitions
-- statement:
--   Definitions for module `Bootstrap` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.HBound`: $\Delta (Q, k, T, N) \ll _\varepsilon  (QkTN)^\varepsilon  F(Q, k, T, N)$.
--   - `Young.Hybrid.H1`: Young's hypothesis $H1(e)$: $\Delta  \ll  X^\varepsilon  (Q^2kT + N^e)$.
--   - `Young.Hybrid.H2`: Young's hypothesis $H2(e)$: $\Delta  \ll  X^\varepsilon  ((Q^2kT)^e + N)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Bootstrap.lean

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
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The bootstrap of Section 2: Theorems 1.5 and 1.6 imply Theorem 1.1

`H1 e`: `Δ ≪ X^ε (Q²kT + N^e)` and `H2 e`: `Δ ≪ X^ε ((Q²kT)^e + N)`, with `X = QkTN`.
The trivial bound gives `H2 2` (`h2_two`).  Young's Proposition 2.6 (`h1_of_h2`) and
Proposition 2.5 (`h2_of_h1`) improve `e` to `2 - 1/e`, and `H1 e` for `e` close to `1` gives
Theorem 1.1 (`theorem11_of_h1`).  This file: the setup, Lemmas 2.3 and 2.4, and the two ends of
the chain.
-/

open Finset Real

namespace Young.Hybrid

/-- `Δ(Q, k, T, N) ≪_ε (QkTN)^ε F(Q, k, T, N)`. -/
def HBound (Θ : ThetaSel) (F : ℝ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * F Q k T N)

/-- Young's hypothesis `H1(e)`: `Δ ≪ X^ε (Q²kT + N^e)`. -/
def H1 (Θ : ThetaSel) (e : ℝ) : Prop := HBound Θ fun Q k T N ↦ Q ^ 2 * k * T + N ^ e

/-- Young's hypothesis `H2(e)`: `Δ ≪ X^ε ((Q²kT)^e + N)`. -/
def H2 (Θ : ThetaSel) (e : ℝ) : Prop := HBound Θ fun Q k T N ↦ (Q ^ 2 * k * T) ^ e + N













/-! ### The two ends of the chain -/











end Young.Hybrid


