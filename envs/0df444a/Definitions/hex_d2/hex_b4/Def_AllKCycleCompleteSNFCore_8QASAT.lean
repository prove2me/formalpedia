-- Prove2me | Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT
-- name    : AllKCycleCompleteSNFCore_8QASAT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:51:59.162675+00:00
-- url     : https://prove2.me/theorems/d2b49a8b-4488-5cf0-a4fb-3a6ee7cf41ac
-- title:
--   Core Lean 4 Definitions for Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schu
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/AllKCycleCompleteSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-1FMK91QSZQ8QASAT`](https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean (definitions)

/-
  AllKCycleCompleteSNFCore.lean
  Frontier F88 (ARR-2026-1FMK91QSZQ8QASAT) — Standalone Constructive Lean 4.36.0 Core
  Zero Mathlib dependencies; strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.
  Compiles cleanly under `lean -DwarningAsError=true`.

  Scope (honest scalar divisibility, coprimality, and arithmetic core):
  - thm1_all_kcycle_coprimality_core: proves constructively for ALL n, k, D:
    gcd(k, B) = 1, g_k | g_A, gcd(g_k, g_B) = 1, gcd(g_k, g_AB) = 1, q := g_A / g_k | D,
    g_AB | q, gcd(D / q, n / g_A) = 1, and gcd(n - B, n - B + 1) = 1 (the consecutive-integer
    coprimality key to Case C of Theorem 4.1).
  - thm2_lcm_mu_and_unit_coprimality_core: proves constructively that L := (g_A * g_B) / g_AB
    divides n, mu := n / L divides both n / g_A and n / g_B, and therefore BOTH gcd(D / q, mu) = 1
    and gcd(B / g_B, mu) = 1 unconditionally (underlying elementary-divisor chain separation and
    invertibility of the dual-ramp unit s_1 = (D/q)*(B/g_B) mod mu in Theorem 4.1).
  - thm3_layer_sum_and_divisibility_core: proves by induction the layer-cake transmission identity
    layerSum n k D + k * D * (D - 1) = D * (n - 1) and direct divisibility D | layerSum n k D.
  - thm4_finite_exact_certificates: zero-axiom `decide` verification of all key non-coprime and
    simultaneous showcase parameters (C_21^4, C_24^4, C_32^5, C_36^5, C_36^15, C_105^10, C_114^10).
-/

namespace AllKCycleCompleteSNFCore

/-! ### Helper Lemmas -/

def layerSum (n k : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => layerSum n k d + (n - 1 - 2 * d * k)

/-! ### Theorem 1: Universal Coprimality & Divisibility Core -/

/-! ### Theorem 2: Exact LCM Divisibility & Dual-Ramp Unit Coprimality Core -/

/-! ### Theorem 3: Layer-Cake Transmission Sum & Direct Divisibility Core -/

/-! ### Theorem 4: Zero-Axiom Concrete Non-Coprime & Simultaneous Certificates (`decide`) -/

end AllKCycleCompleteSNFCore


