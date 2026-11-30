-- Prove2me | Definitions.hex_9f.hex_f8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_RootDiscriminantPowerBounds
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_RootDiscriminantPowerBounds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:25:55.1083+00:00
-- url     : https://prove2.me/theorems/9ff87c8d-fe27-5328-9f36-4fd96080127d
-- title:
--   Root Discriminant Power Bounds
-- statement:
--   Definitions and structural lemmas for Root Discriminant Power Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/ExplicitConstants/RootDiscriminantPowerBounds.lean

import Definitions.hex_4e.hex_7f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_ExistsDLogBetweenSplitting
import Definitions.hex_f8.hex_c2.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_PowerBoundWithOrderConstant
import Mathlib
import Definitions.hex_13.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_TopDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set Real
namespace KStar.Consta.Params
variable (P : Params)
structure RowsAtH (o : ℕ) (C X x : ℝ) (q₁ d n cond : ℕ) (t : ℝ) : Prop
    extends P.RowsAt X x q₁ d n cond t where
  loglog : 1 ≤ Real.log (Real.log x)
  cond_alt : Real.log cond ≤ 3 * P.z' X
  x4H : 16 * P.CT o ≤ x ^ (2 * P.eps / 3)
  power_le_size_over_log : 6 * x ^ 5 ≤ (q₁ : ℝ) / Real.log q₁ ∧ 6 * x ^ 5 ≤ (d : ℝ) / Real.log d
  cubic_delta_bounds : 385 * x ^ C * x ^ C * x ^ C * P.delX x ≤ 1 ∧ 385 * x ^ C * x ^ C * x ^ C * P.delZ X ≤ 1
  root_discriminant_power_bounds : ∀ rd : ℝ, Real.sqrt d ≤ rd → Real.exp (P.z X) ≤ rd ^ 7 ∧ x ^ (2 * P.Ct) ≤ rd ^ 7
  inert_prime_digit_bound : ∀ (l j : ℕ) (lA : ℝ), l.Prime → ¬ SplitsIn d l → lA ≤ x ^ 5 →
    IsLeast {i : ℕ | lA ≤ ((l : ℝ) - 1) ^ i} j →
      j ≤ P.jmax ∧ 2 * (j : ℝ) + 2 ≤ P.Lw x ∧ (j : ℝ) + 1 ≤ P.Jeps
  l2 : ∀ (k : ℝ) (S : Set ℕ), 1 ≤ k → k ≤ 2 * x ^ (9 / 2 + 10 * P.eps) →
    (∀ p ∈ S, p.Prime ∧ ¬ SplitsIn d p) → (L2 k x S : ℝ) ≤ P.Lbar
  de2 : x ^ (-P.eps) ≤ 1 / (4 * P.Lw x)
  pair : 8 * P.q < q₁ ∧ 8 * P.q < d ∧ jacobiSym (-(q₁ : ℤ)) d = -1
end KStar.Consta.Params


