-- Prove2me | Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ
-- name    : CrownMobiusSNFCore_8X88DZ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T03:24:29.023632+00:00
-- url     : https://prove2.me/theorems/cd55355f-f8e9-50ef-b753-4d28abaca819
-- title:
--   Core Lean 4 Definitions for Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, and Pell-Lucas Collapse** (`ARR-2026-5AHR0YSZ4A8X88DZ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CrownMobiusSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-5AHR0YSZ4A8X88DZ`](https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean (definitions)

/-!
F133 Lean 4.36.0 Auxiliary Constructive Kernel (Mathlib-free).
Proves 16 public integer arithmetic, divisibility, dimension-balance,
Chebyshev recurrence (T_m(2), V_m(2)), and Pell-Lucas (H_m) theorems
supporting the analytic theorems of F133 on crown graphs S_n^0 and Mobius
ladders M_{2n}.
Honest boundary: formalizes these 16 public scalar/recurrence theorems rather
than general Z-module Smith normal form classification.
-/

namespace FrontierF133

/-- Chebyshev T_m(2) sequence satisfying u_{k+1} = 4*u_k - u_{k-1}, u_0 = 1, u_1 = 2. -/
def chebT2 : Nat → Int
  | 0 => 1
  | 1 => 2
  | k + 2 => 4 * chebT2 (k + 1) - chebT2 k

/-- Chebyshev V_m(2) sequence for odd Mobius L: v_0 = 1, v_1 = 3, v_{k+1} = 4*v_k - v_{k-1}. -/
def chebV4 : Nat → Int
  | 0 => 1
  | 1 => 3
  | k + 2 => 4 * chebV4 (k + 1) - chebV4 k

/-- Half Pell-Lucas sequence H_m: H_0 = 1, H_1 = 1, H_{k+2} = 2*H_{k+1} + H_k. -/
def pellLucasH : Nat → Int
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 * pellLucasH (k + 1) + pellLucasH k

-- 1. Crown graph L/Q invariant-factor divisibility chain:
-- (n - 2) | n*(n - 2) | n*(n - 1)*(n - 2).

-- 2. Crown distance tail divisibility: for g in {1, 3}, (2*g) | (6*q).

-- 3. Crown distance rank balance for n >= 4: 2 + (n - 3) + 2 + (n - 1) = 2*n.

-- 4. Crown L/Q dimension balance for n >= 3: n + 1 + (n - 3) + 2 = 2*n.

-- 5. Chebyshev T_m(2) Cassini invariant: T_{k+1}^2 - 4*T_{k+1}*T_k + T_k^2 = -3.

-- 6. Chebyshev V_m(2) quadratic invariant: v_{k+1}^2 - 4*v_{k+1}*v_k + v_k^2 = -2.

-- 7. Parity invariance of chebV4: every v_m is odd (v_m % 2 = 1).

-- 8. Pell-Lucas Cassini identity: (H_{k+1}^2 - 2*H_{k+1}*H_k - H_k^2)^2 = 4.

-- 9. Mobius odd-distance core top invariant divisor bound: (n + 1)^2 - 2 >= 2 for n >= 1.

-- 10. Mobius even-distance factor bound: 2*m^2 + 2*m - 1 >= 3 for m >= 1.

-- 11. Mobius adjacency mod-6 period split.

-- 12. Crown L(S_4^0) Kirchhoff spanning-tree count tau(S_4^0) = tau(Q_3) = prod s_i^+(L) = 384.

-- 13. Exact recurrence evaluations for M_10 (chebV4 2 = 11), M_12 (chebT2 3 = 26), and M_8 (pellLucasH 2 = 3).

-- 14. Half Pell-Lucas parity invariance: H_m is odd for all m.

-- 15. Even Mobius Perron factor P_m = 2*m^2 + 2*m - 1 (valid for m >= 1) is always odd.

-- 16. Mobius odd-distance Perron divisor parity: (n + 1)^2 - 2 is even for odd n.

end FrontierF133


