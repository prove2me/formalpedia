-- Prove2me | Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
-- name    : Young_Hybrid_SInftyBox
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:45:45.010571+00:00
-- url     : https://prove2.me/theorems/8f1a8bd1-d2c2-51c5-b5ce-38cb28b28180
-- title:
--   Young hybrid large sieve: SInftyBox definitions
-- statement:
--   Definitions for module `SInftyBox` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.boxCut`: The restriction of $\alpha $ to the dyadic box $[2^a, 2^{a+1}) \times  [2^b, 2^{b+1})$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInftyBox.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Dyadic boxes (blueprint, Prop. 5.5, reduction 2)

Splitting `α = Σ_{a,b} α_{a,b}` by `p₁ ∈ [2^a, 2^{a+1})` and `p₂ ∈ [2^b, 2^{b+1})`, the smooth sum
satisfies `S(α) ≤ (L+1)² Σ_{a,b} S(α_{a,b})` (Cauchy–Schwarz), with `L = ⌊log₂ N⌋`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

open scoped Classical in
/-- The restriction of `α` to the dyadic box `[2^a, 2^{a+1}) × [2^b, 2^{b+1})`. -/
noncomputable def boxCut (a b : ℕ) (α : ℕ × ℕ → ℂ) (p : ℕ × ℕ) : ℂ :=
  if 2 ^ a ≤ p.1 ∧ p.1 < 2 ^ (a + 1) ∧ 2 ^ b ≤ p.2 ∧ p.2 < 2 ^ (b + 1) then α p else 0



















end Young.Hybrid


