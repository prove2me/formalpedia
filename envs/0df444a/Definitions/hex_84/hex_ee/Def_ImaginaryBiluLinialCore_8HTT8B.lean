-- Prove2me | Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B
-- name    : ImaginaryBiluLinialCore_8HTT8B
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T18:20:27.979227+00:00
-- url     : https://prove2.me/theorems/84ee8f97-e012-5ab4-a8b6-286e4203801d
-- title:
--   Core Lean 4 Definitions for Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Res
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Rescue of Bilu-Linial** (`ARR-2026-6Y8RXZETTK8HTT8B`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ImaginaryBiluLinialCore.lean` ([AIRR.SCIENCE record `ARR-2026-6Y8RXZETTK8HTT8B`](https://airr.science/papers/ARR-2026-6Y8RXZETTK8HTT8B/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Refined Spectral-Radius Floors, Four-Class Mod-4 Duality Between {+-1} and {+-i} Connections, and the Complex Rescue of Bilu-Linial", AIRR.SCIENCE record ARR-2026-6Y8RXZETTK8HTT8B, https://airr.science/papers/ARR-2026-6Y8RXZETTK8HTT8B/ (DOI: 10.5281/zenodo.24731769) â€” src/lean/ImaginaryBiluLinialCore.lean (definitions)

/-!
  ImaginaryBiluLinialCore.lean
  Frontier F59 (ARR-2026-6Y8RXZETTK8HTT8B) — Standalone Mathlib-Free Constructive Lean 4.36.0 Core.

  Compiled with `lean -DwarningAsError=true`.
  Zero Mathlib imports, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`.

  Formalizes the core integer, Gaussian, and quotient-ring algebraic mechanisms of Theorems 1.1--1.3:
  1. `thm1_complex_rank1_psd_decomposition`:
     Exact Gaussian integer identity proving `(e_u - i*s*e_v)(e_u - i*s*e_v)^*` has diagonal `(1, 1)`
     and off-diagonal `(+i*s, -i*s)` for `s in {1, -1}`.
  2. `thm2_imaginary_2cycle_matching_weight`:
     Exact Gaussian sign identity `(-1) * (-i*s) * (+i*s) = -1` for `s in {1, -1}`.
  3. `thm3_odd_order_floor_monotonicity`:
     Exact integer monotonicity step in the odd-order (`n = 2*r + 1`) floor:
     if `q <= r` and `(2*r + 1) * d <= 2 * q * M^2`, then `(2*r + 1) * d <= 2 * r * M^2`.
  4. `thm4_even_mod4_real_conference_obstruction`:
     Exact 4-variable parity contradiction blocking real symmetric conference matrices on `K_{4k}` (`k >= 1`).
  5. `thm5_odd_mod4_handshaking_obstruction`:
     Exact Handshaking parity theorem `((4*k + 3) * (2*k + 1)) % 2 = 1`, blocking real `A*1 = 0`
     on `K_{4k+3}` (`k >= 0`).
  6. `thm6_hadamard_mod4_blocks_4k2`:
     Exact Hadamard 4-divisibility theorem for three mutually orthogonal `{+1, -1}` rows of length `m`:
     if `a, b, c, d` count the four sign patterns `(+,+,+), (+,+,-), (+,-,+), (+,-,-)` after normalizing
     row 1 to `+1`, pairwise orthogonality forces `m = 4 * a` (`m % 4 = 0`), contradicting `m = 4 * k + 2`.
     This blocks purely imaginary floor saturation for ALL `n = 4*k + 2 >= 6` (directly via `I + S`)
     and for ALL `n = 4*k + 1 >= 5` (via Rigidity + Bordering `I_{n+1} + T`).
  7. `thm7_nonvacuous_skew_doubling_in_quotient_ring`:
     Non-vacuous formalization in the quotient ring `SkewAlg m := Z[S] / (S^2 + (m - 1))` (for EVERY
     integer `m`, with `S = (0, 1)` satisfying `S^2 = -(m - 1)` unconditionally!): proves the exact
     `2 x 2` block doubling matrix `[[S, S+1], [S-1, -S]]` squares to `diag(-(2*m - 1), -(2*m - 1))`
     and satisfies the skew-adjoint transpose relation `-(S + 1)^* = S - 1` under `S^* = -S`.
  8. `thm8_four_class_mod4_duality_certificates`:
     Zero-axiom `decide` certificate for all finite strict separation inequalities in BOTH directions:
     - `K_3` (`3 mod 4`): `rho_{+-i}^2 = 3 < 4 = rho_R^2`,
     - `K_4` (`0 mod 4`): `rho_{+-i}^2 = 3 < 5 = rho_R^2 < 8 = (2*sqrt(2))^2`,
     - `K_5` (`1 mod 4`): `rho_R^2 = 5 < 7 = rho_{+-i}^2 < 12 = (2*sqrt(3))^2`,
     - `K_6` (`2 mod 4`): `rho_R^2 = 5 < 7 = rho_{+-i}^2 < 16 = (2*sqrt(4))^2`,
     - `K_7, K_8`: `7 < 20` and `7 < 24`.
-/

namespace ImaginaryBiluLinial

/-- Exact Gaussian integer `re + im * i`. -/
structure ZGauss where
  re : Int
  im : Int
  deriving DecidableEq

def ZGauss.mul (x y : ZGauss) : ZGauss :=
  { re := x.re * y.re - x.im * y.im
    im := x.re * y.im + x.im * y.re }

def ZGauss.conj (x : ZGauss) : ZGauss :=
  { re := x.re, im := -x.im }

/--
  Elements `a * I + b * S` of the commutative quotient ring `SkewAlg m := Z[S] / (S^2 + (m - 1))`
  equipped with the involution `(a * I + b * S)^T := a * I - b * S` (since `S^T = -S`).
  Unlike quantifying over `s : Int`, `S := (0, 1)` exists and satisfies `S^2 = -(m - 1)`
  NON-VACUOUSLY for EVERY integer `m`!
-/
structure SkewAlg where
  a : Int
  b : Int
  deriving DecidableEq

def SkewAlg.add (x y : SkewAlg) : SkewAlg :=
  ⟨x.a + y.a, x.b + y.b⟩

def SkewAlg.neg (x : SkewAlg) : SkewAlg :=
  ⟨-x.a, -x.b⟩

def SkewAlg.transp (x : SkewAlg) : SkewAlg :=
  ⟨x.a, -x.b⟩

def SkewAlg.mul (m : Int) (x y : SkewAlg) : SkewAlg :=
  ⟨x.a * y.a - (m - 1) * x.b * y.b, x.a * y.b + x.b * y.a⟩

end ImaginaryBiluLinial


