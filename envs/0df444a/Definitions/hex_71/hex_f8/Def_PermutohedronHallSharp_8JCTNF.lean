-- Prove2me | Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF
-- name    : PermutohedronHallSharp_8JCTNF
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T16:25:53.213917+00:00
-- url     : https://prove2.me/theorems/71f8b353-694d-5972-bd87-5582ac15e9a2
-- title:
--   Core Lean 4 Definitions for Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Permutohedron** (`ARR-2026-7BPERK0VQE8JCTNF`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PermutohedronHallSharp.lean` ([AIRR.SCIENCE record `ARR-2026-7BPERK0VQE8JCTNF`](https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean (definitions)

/-
  PermutohedronHallSharp.lean
  Standalone zero-dependency Lean 4.36.0 formalization of OV-4 (ARR-2026-7BPERK0VQE8JCTNF):
    "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup,
     and Complete Normalized-Matching Dichotomy for the Face Lattice of the Permutohedron"
  (Upgrading & resolving Open Questions 1-2 of Giovanni Rossi, arXiv:2611.34537v1, Nov 2026):
    1. Exact Optimal Case (a) Potential (scaled by 208, S_0 = 6):
         Omega(1)=0, Omega(2)=116, Omega(3)=246, Omega(4)=392, Omega(5)=570,
         Omega(s) = 150*(s - 1) for all s >= 6.
       Proves for ALL x, y >= 1:
         - Defect floor d(x) = Omega(x) - 150*x >= -208 (attained uniquely at x = 4),
         - Pair RHS nonnegativity: Omega(x) + Omega(y) + 416 - 150*(x + y) >= 0,
         - Universal tail split inequality for ALL s >= 7:
             300 <= s * twoRhsA 2 (s - 2),
         - Universal superadditivity: Omega(x + y) >= Omega(x) + Omega(y),
         - Exact small-s split weights for s = 2..6 and boundary cap h(s) <= 104.
    2. Unconditional Infinite-Support 5-Pair Farkas Ceiling & Complementary-Slackness Rigidity
       (Theorem 2):
         - case_a_unconditional_farkas_ceiling: 104 * lamNum <= 75 * lamDen for ANY support S <= inf.
         - case_a_farkas_rigidity_unique: equality 104 * lamNum = 75 * lamDen UNIQUELY pins
           k44 = 0, k11, k12, k13, k22, and Omega(2), Omega(3), Omega(4)!
    3. Case (b) Window Compression (S = 8 width 1/4992 = 64/3x narrower; S = 10 width 2447/12397944)
       AND Super-Exponential Monotone-Operator Blowup Induction (Theorem 3):
         - window_compression_and_cascade_order: exact rational ordering of all thresholds.
         - case_b_s8_ubar_and_boundary_exact: exact S = 8 integer table & boundary g_min.
         - case_b_superexponential_blowup_step: universal inductive blowup for all s >= 17.
    4. Exact Positive Boundary Dichotomy & Universal Non-Asymptotic NMP Failure (Theorems 4-5):
         - nmp_j_eq_n_minus_2_flow_exact: exact closed-form S_n-invariant NMP flow for j = n - 2
           for ALL n >= 4 (exact inflow R_n = (n-2)(3n-5)/(12(n-1)) at endpoints & interior).
         - nmp_base_dominance_nine_fourths: 4 * (j + 1)^j >= 9 * j^j for EVERY j >= 2
           (plus (9/8)^10 > 3, powering the explicit non-asymptotic threshold n >= 10*j*ln(3j)).
         - nmp_exact_witnesses: exact singleton (n=12, j=2) and balanced-orbit M=7 (n=20, j=3).

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Verification: `lean -DwarningAsError=true PermutohedronHallSharp.lean`
                (0 sorry, 0 Classical.choice, 0 custom axioms).
-/

namespace PermutohedronHallSharp

/-! ### 1. Exact Optimal Case (a) Potential (`104*j <= 75*n - 104`, Scaled by 208) -/

/-- Exact integer-scaled block potential `Omega(s)` (scaled by `208`) achieving slope `75/104`. -/
def omegaA : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 116
  | 3 => 246
  | 4 => 392
  | 5 => 570
  | s => 150 * (Int.ofNat s - 1)

/-- Twice the pair-inequality RHS (scaled by `208`):
    `2 * RHS(x, y) = Omega(x) + Omega(y) + 416 - 150 * (x + y)`. -/
def twoRhsA (x y : Nat) : Int :=
  omegaA x + omegaA y + 416 - 150 * (Int.ofNat x + Int.ofNat y)

/-! ### 2. Infinite-Support 5-Pair Farkas Ceiling & Complementary-Slackness Rigidity -/

/-! ### 3. Case (b) Window Compression, Phase-Transition Cascade & Blowup Induction -/

/-- Exact integer table `768 * K(x, y)` for Theorem 1(b) (`lam = 277/384`, `S = 8`). -/
def kB8 : Nat → Nat → Int
  | 1, 1 => 214
  | 1, 2 => 151 | 2, 1 => 151
  | 1, 3 => 113 | 3, 1 => 113
  | 1, 4 => 99  | 4, 1 => 99
  | 1, 5 => 101 | 5, 1 => 101
  | 1, 6 => 95  | 6, 1 => 95
  | 1, 7 => 15  | 7, 1 => 15
  | 2, 2 => 88
  | 2, 3 => 50  | 3, 2 => 50
  | 2, 4 => 36  | 4, 2 => 36
  | 2, 5 => 38  | 5, 2 => 38
  | 2, 6 => 32  | 6, 2 => 32
  | 3, 3 => 12
  | _, _ => 0

/-- Exact integer table `768 * ubar(s)` for Theorem 1(b) (`lam = 277/384`, `S = 8`). -/
def ubarB8 : Nat → Int
  | 1 => 0
  | 2 => 428
  | 3 => 906
  | 4 => 1432
  | 5 => 1990
  | 6 => 2532
  | 7 => 2926
  | 8 => 2032
  | _ => 0

/-! ### 4. Exact Positive Boundary Dichotomy (`j = n - 2`) & Non-Asymptotic NMP Failure -/

end PermutohedronHallSharp


