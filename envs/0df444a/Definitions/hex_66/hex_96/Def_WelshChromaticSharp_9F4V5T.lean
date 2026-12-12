-- Prove2me | Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
-- name    : WelshChromaticSharp_9F4V5T
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T19:03:13.689133+00:00
-- url     : https://prove2.me/theorems/66968cea-2268-5c5a-964b-95f3d4909b5d
-- title:
--   Core Lean 4 Definitions for Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Si
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Sided Clique-Sum Closure, C_4-Books, and Exact Complete Bipartite Classification for Zhang-Dong's Problem 6** (`ARR-2026-28RSMA452B9F4V5T`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/WelshChromaticSharp.lean` ([AIRR.SCIENCE record `ARR-2026-28RSMA452B9F4V5T`](https://airr.science/papers/ARR-2026-28RSMA452B9F4V5T/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Golden-Ratio Cycle Threshold phi^2, Complete Generalized-Wheel Classification (C_6 + K_8 Phase Transition), Sharp Two-Sided Clique-Sum Closure, C_4-Books, and E", AIRR.SCIENCE record ARR-2026-28RSMA452B9F4V5T, https://airr.science/papers/ARR-2026-28RSMA452B9F4V5T/ (DOI: 10.5281/zenodo.24731708) — lean/WelshChromaticSharp.lean (definitions)

/-
  WelshChromaticSharp.lean
  Zero-dependency Lean 4.36.0 formalization (0 sorry, 0 warnings, 0 Classical.choice)
  for Zhang & Dong's Problem 6 (arXiv:2611.32465v1, Section 5):
    - Golden-ratio uniform cycle threshold φ² = (3 + √5)/2
    - Complete generalized-wheel classification W_n^(m) = C_n + K_m (C_6 + K_8 transition)
    - Sharp two-sided clique-sum closure (positive on x ≥ max(ω, 3) + 0-, 1-, and 2-sum breakdown at ω = 2)
    - Exact C_4-book classification B_m(4)
    - Complete all-m bipartite classification for K_{2,m}, K_{3,m} (incl. all-k 2-reduced K_{3,2k}), and K_{4,m}.

  Headline Theorems (11/11 machine-checked, #print axioms audited at EOF):
    1. `apex_join_welsh_identity`                 [propext only]: Universal exact identity
         Δ_{G+K_1}(x) = (x^2 - 1) Δ_G(x - 1) + P_G(x - 1)^2 & apex-join closure.
    2. `unit_disk_quadratic_welsh_bound`          [0 Classical.choice]: Universal unit-disk factor bound
         Q(t)^2 - Q(t - q) Q(t + q) ≥ q^4 for Q(u) = (u - a)^2 + b^2, a^2 + b^2 ≤ q^2, t ≥ 2q.
    3. `odd_cycle_2sum_reduced_welsh_all_k`       [all k ≥ 1, all rational t = p/q ≥ 2]:
         2-reduced odd-cycle polynomial Q_{2k+1}(1+t) = (t^{2k}-1)/(t+1) satisfies Δ_Q > 0 on x ≥ 3
         (and on [2, 3) immediately since Q_{2k+1}(x-1) < 0 < Q_{2k+1}(x+1)).
    4. `golden_ratio_even_cycle_upper_bound_all_n`[all n ≥ 3, all rational t = p/q ≥ φ]:
         For all p, q ≥ 1 with p^2 ≥ p*q + q^2, Δ_{C_n}(1 + p/q) > 0 unconditionally,
         establishing φ^2 = (3 + √5)/2 as the sharp uniform cycle threshold.
    5. `c6_km_phase_transition_and_wheels_all_n_m`:
         Complete generalized-wheel W_n^(m) = C_n + K_m phase transition:
         (a) C_6 + K_m fails at m + 11/5 for every m ∈ {0..7};
         (b) C_6 + K_8 passes for ALL rational x = 10 + a/b ≥ 10 (4-interval Bernstein cert),
             hence C_6 + K_m passes for ALL m ≥ 8 by apex-join closure;
         (c) C_n + K_m fails at m + 17/8 for ALL n ≥ 8 and ALL m ≥ 0 simultaneously.
    6. `c4_books_exact_classification_all_m`:
         (a) 1-reduced C_4 positivity (all C_4--chordal 0- and 1-sums pass Problem 6);
         (b) B_2(4) passes for ALL rational x = 2 + a/b ≥ 2 (2-interval Bernstein cert);
         (c) B_m(4) fails at 9/4 for ALL m ≥ 3 (minimal 2-sum breakdown).
    7. `k2m_exact_classification_all_m`:
         Complete K_{2,m} classification (all odd m 2-reduced positive, m=4 SOS, all even m ≥ 6 fail at 21/10).
    8. `k3m_k4m_bipartite_failure_all_m`:
         Universal all-m failure of K_{3,2k+1} (all k ≥ 1 at 12/5), K_{3,4} positivity, AND
         universal all-m dual-window failure of K_{4,m} (ALL even m = 2k ≥ 4 at 5/2 AND ALL odd m = 2k+1 ≥ 5 at 16/5).
    9. `k3_even_2sum_reduced_welsh_all_k`:
         Complete all-k 2-reduced positivity of K_{3,2k} for EVERY k ≥ 2 and EVERY rational x ≥ 2.
   10. `clique_sum_non_closure_at_omega2`         [0 axioms]:
         Exact rfl certificates at x = 21/10 proving 0-, 1-, and 2-sums of W_2^+ generators
         (C_5 ⊔ C_5, C_5 ⊕_{K_1} C_5, B_2(5), K_{2,3} ⊕_{K_2} K_{2,3}, K_{3,4} ⊕_{K_2} K_{3,4}) all fail at ω = 2.
-/

namespace WelshChromaticSharp

-- ============================================================================
-- Helper lemmas (pure Nat / Int core — ZERO by_cases, ZERO Classical.choice!)
-- ============================================================================

-- ============================================================================
-- Homogeneous univariate polynomial arithmetic & Bernstein positivity engine
-- (100% constructive using Int.lt_or_ge & 0 < cs.length — ZERO Classical.choice!)
-- ============================================================================

def evalHomAux : List Int → Int → Int → Int → Int
  | [], _, _, _ => 0
  | [c], _, xPow, _ => c * xPow
  | c :: cs, x, xPow, y => c * xPow * (y ^ cs.length) + evalHomAux cs x (xPow * x) y

def evalHom (cs : List Int) (x y : Int) : Int :=
  evalHomAux cs x 1 y

def allPos : List Int → Bool
  | [] => true
  | c :: cs => decide (0 < c) && allPos cs

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (k : Int) : List Int → List Int
  | [] => []
  | x :: xs => (k * x) :: polyScale k xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul (polyPow p n) p

def evalDegAux : List Int → Nat → Int → Int → Int → Int
  | [], _, _, _, _ => 0
  | c :: cs, d, x, xPow, y => c * xPow * (y ^ d) + evalDegAux cs (d - 1) x (xPow * x) y

def evalDeg (cs : List Int) (d : Nat) (x y : Int) : Int :=
  evalDegAux cs d x 1 y

def bernsteinPolyAux (p1 p2 q1 q2 : Int) : List Int → Nat → Nat → List Int
  | [], _, _ => []
  | c :: cs, k, rem =>
      let term := polyScale c (polyMul (polyPow [p1, p2] k) (polyPow [q1, q2] rem))
      polyAdd term (bernsteinPolyAux p1 p2 q1 q2 cs (k + 1) (rem - 1))

def bernsteinPoly (cs : List Int) (p1 p2 q1 q2 : Int) : List Int :=
  bernsteinPolyAux p1 p2 q1 q2 cs 0 (cs.length - 1)

-- ============================================================================
-- THEOREM 1 [propext only]: Universal Apex-Join Identity & Closure
-- ============================================================================

-- ============================================================================
-- THEOREM 2: Universal Unit-Disk Quadratic Factor Bound
-- ============================================================================

-- ============================================================================
-- THEOREM 3: Universal Odd-Cycle 2-Sum Reduced Positivity (ALL k ≥ 1, ALL t ≥ 2)
-- ============================================================================

-- ============================================================================
-- THEOREM 4: Golden-Ratio Uniform Cycle Threshold φ^2 = (3 + √5) / 2
-- ============================================================================

-- ============================================================================
-- THEOREM 5: Generalized Wheels W_n^(m) = C_n + K_m & C_6 + K_8 Phase Transition
-- ============================================================================

def H8_coeffs : List Int :=
  [120, -560, -1466, 2290, 13996, 29015, 36891, 31506, 18230, 6995, 1695, 234, 14]

def check_c6_km_fail (m : Nat) : Bool :=
  decide ((5 * m + 11) * 16 * (6 ^ 6 + 6 * 5 ^ 5) ^ 2 <
          (5 * m + 16) * 11 * (1 + 5 ^ 5) * (11 ^ 6 + 11 * 5 ^ 5))

-- ============================================================================
-- THEOREM 6: 1-Reduced C_4 Positivity & Exact C_4-Book B_m(4) Classification
-- ============================================================================

def B24_coeffs : List Int :=
  [4, -26, 2, 152, 276, 354, 406, 340, 176, 50, 6]

-- ============================================================================
-- THEOREM 7: Complete Classification of Complete Bipartite Graphs K_{2,m}
-- ============================================================================

def K24_coeffs : List Int :=
  [4, -18, 166, 498, 473, 246, 180, 176, 113, 40, 6]

-- ============================================================================
-- THEOREM 8: K_{3,m} Opposite-Parity Law & K_{4,m} Dual-Window Breakdown
-- ============================================================================

def K34_poly : List Int :=
  [4, -8, 121, 560, 1296, 1876, 1793, 1264, 725, 324, 100, 16]

def pKabInt (a b : Nat) (num den : Int) : Int :=
  let f1 := num
  let f2 := num * (num - den)
  let f3 := f2 * (num - 2 * den)
  let f4 := f3 * (num - 3 * den)
  if a == 3 then
    f1 * den ^ 2 * (num - den) ^ b
    + 3 * f2 * den * (num - 2 * den) ^ b
    + f3 * (num - 3 * den) ^ b
  else
    f1 * den ^ 3 * (num - den) ^ b
    + 7 * f2 * den ^ 2 * (num - 2 * den) ^ b
    + 6 * f3 * den * (num - 3 * den) ^ b
    + f4 * (num - 4 * den) ^ b

def checkKabFail (a b : Nat) (num den : Int) : Bool :=
  let p0 := pKabInt a b num den
  let pm := pKabInt a b (num - den) den
  let pp := pKabInt a b (num + den) den
  decide (p0 * p0 < pm * pp)

-- ============================================================================
-- SECTION 9: COMPLETE ALL-k 2-REDUCED PROOF FOR K_{3, 2k} (k >= 2, ALL x >= 2)
-- ============================================================================

def K3mRed0 (m : Nat) (a b : Int) : Int :=
  b ^ 2 * (a + b) ^ (m - 1) + 3 * b * a ^ m + a * (a - b) ^ m

def K3mRedMinus (m : Nat) (a b : Int) : Int :=
  b ^ 2 * a ^ (m - 1) + 3 * b * (a - b) ^ m + (a - b) * (a - 2 * b) ^ m

def K3mRedPlus (m : Nat) (a b : Int) : Int :=
  b ^ 2 * (a + 2 * b) ^ (m - 1) + 3 * b * (a + b) ^ m + (a + b) * a ^ m

-- ============================================================================
-- SECTION 10: SHARP 0-, 1-, AND 2-SUM NON-CLOSURE BARRIER AT ω = 2 (x = 21/10)
-- ============================================================================

-- Exact cleared integer chromatic polynomials at x = num/10 (den = 10):
--   P_{C_5}(num/10) * 10^5 = (num - 10)^5 - 10^4 * (num - 10)
--   P_{K_{2,3}}(num/10) * 10^5 = 10 * num * (num - 10)^3 + num * (num - 10) * (num - 20)^3
--   P_{K_{3,4}}(num/10) * 10^7 = num * 10^2 * (num - 10)^4 + 3 * num * (num - 10) * 10 * (num - 20)^4
--                                + num * (num - 10) * (num - 20) * (num - 30)^4
-- For a k-clique sum G ⊕_{K_k} G: P(x) = P_G(x)^2 / (x)_k, so clearing denominators
-- gives P(x)^2 < P(x-1) P(x+1)  <==>  P_G(x)^4 * (x-1)_k * (x+1)_k < P_G(x-1)^2 * P_G(x+1)^2 * (x)_k^2.

def pC5_10 (num : Int) : Int :=
  (num - 10) ^ 5 - 10000 * (num - 10)

def pK23_10 (num : Int) : Int :=
  10 * num * (num - 10) ^ 3 + num * (num - 10) * (num - 20) ^ 3

def pK34_10 (num : Int) : Int :=
  num * 100 * (num - 10) ^ 4
  + 3 * num * (num - 10) * 10 * (num - 20) ^ 4
  + num * (num - 10) * (num - 20) * (num - 30) ^ 4

def selfCliqueSumFail10 (pFn : Int → Int) (k : Nat) (num : Int) : Bool :=
  let p0 := pFn num
  let pm := pFn (num - 10)
  let pp := pFn (num + 10)
  let ff (n : Int) : Int :=
    if k == 0 then 1
    else if k == 1 then n
    else n * (n - 10)
  let f0 := ff num
  let fm := ff (num - 10)
  let fp := ff (num + 10)
  decide (p0 ^ 4 * fm * fp < pm ^ 2 * pp ^ 2 * f0 ^ 2)

end WelshChromaticSharp

-- Mandatory #print axioms audit (must contain ZERO sorryAx and ZERO Classical.choice)


