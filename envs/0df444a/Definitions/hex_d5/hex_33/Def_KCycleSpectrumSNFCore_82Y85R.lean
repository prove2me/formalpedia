-- Prove2me | Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R
-- name    : KCycleSpectrumSNFCore_82Y85R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T16:35:13.289628+00:00
-- url     : https://prove2.me/theorems/d533d9cf-84dc-51d6-85a1-41073a397239
-- title:
--   Core Lean 4 Definitions for Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Norma
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cycle-Power Distance Matrices D(C_n^k)** (`ARR-2026-7F5A6A5WXB82Y85R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/KCycleSpectrumSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-7F5A6A5WXB82Y85R`](https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Graham-Pollak Phase Classification, Universal Cyclotomic Pseudodeterminant Law, Coprime-Singularity Smith Normal Form, and k-Path Inertia Bridge for Cy", AIRR.SCIENCE record ARR-2026-7F5A6A5WXB82Y85R, https://airr.science/papers/ARR-2026-7F5A6A5WXB82Y85R/ â€” src/lean/KCycleSpectrumSNFCore.lean (definitions)

/-
  KCycleSpectrumSNFCore.lean
  Frontier F87 (ARR-2026-7F5A6A5WXB82Y85R) — Standalone Constructive Lean 4.36.0 Core
  Zero Mathlib dependencies; strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.
  Compiles cleanly under `lean -DwarningAsError=true`.

  Scope (honest scalar, divisibility, coprimality, and interval-inequality core):
  - thm1_pseudodet_exponent_balance_core: proves the exact layer-cake transmission identity,
    direct divisibility D | layerSum n k D, and the exact exponent conservation identity
    underlying Theorem 4.2 (Universal Cyclotomic Pseudodeterminant Law).
  - thm2_coprime_singularity_divisibility_core: proves constructively that for all n, k, D:
    gcd(k, (D - 1)*k + 1) = 1, g_k | g_A, gcd(g_k, g_B) = 1, q := g_A / g_k divides D,
    g_B divides (n - B) (for B <= n), and gcd(g_A, g_B) = 1 implies g_A * g_B | n
    (underlying Theorem 5.2, Universal Coprime-Singularity Smith Normal Form).
  - thm3_graham_pollak_witness_interval_core: proves the exact cleared-denominator witness
    interval inequalities underlying Theorem 3.1 (Complete Graham-Pollak Classification).
  - thm4_finite_exact_certificates: zero-axiom `decide` verification of concrete pseudodeterminants,
    coprime-singularity SNF parameters (including mixed (14,36), (14,40) and nontrivial D/q (6,44), (6,63)),
    and Graham-Pollak nullity certificates.
-/

namespace KCycleSpectrumSNFCore

/-! ### Helpers: Exact Layer-Cake Transmission Sum & Coprimality -/

def layerSum (n k : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => layerSum n k d + (n - 1 - 2 * d * k)

/-! ### Theorem 1: Layer-Cake Transmission Divisibility & Pseudodeterminant Exponent Core -/

/-! ### Theorem 2: Coprime-Singularity Divisibility Core (Theorem 5.2) -/

/-! ### Theorem 3: Graham-Pollak Witness Interval Inequalities (Theorem 3.1 Core) -/

/-! ### Theorem 4: Zero-Axiom Concrete Scalar Certificates (`decide`) -/

end KCycleSpectrumSNFCore


