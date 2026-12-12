-- Prove2me | Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
-- name    : BealLevel3Collapse_8Q9A9K
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T16:18:50.024473+00:00
-- url     : https://prove2.me/theorems/259b5a62-f1e7-5c0b-a1f8-9b40b5471aa0
-- title:
--   Core Lean 4 Definitions for Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes** (`ARR-2026-1Y5Y150A8M8Q9A9K`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/BealLevel3Collapse.lean` ([AIRR.SCIENCE record `ARR-2026-1Y5Y150A8M8Q9A9K`](https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Elimination of the 2|z and 3|z Branches of x^3 + y^{4m} = z^p, Universal Irreducibility on X_0(13), and Higher-Order Non-FLT Blocking Primes", AIRR.SCIENCE record ARR-2026-1Y5Y150A8M8Q9A9K, https://airr.science/papers/ARR-2026-1Y5Y150A8M8Q9A9K/ — lean/BealLevel3Collapse.lean (definitions)

/-
  BealLevel3Collapse.lean
  Cycle #4-#5 — Standalone Lean 4.36.0 (Zero dependencies, Zero sorry, Zero warnings;
  10/12 theorems strictly {propext, Quot.sound}; Theorems 11-12 use {propext, Classical.choice, Quot.sound})
  Proves 12 theorems:
    1. x0_13_P1_always_odd: For all (a,b) not both even, 2 ∤ (a^2 + 5ab + 13b^2).
    2. x0_13_2adic_Q4_odd_parity: If a and b have opposite parity, 2 ∤ Q4(a,b).
    3. x0_13_2adic_Q4_nondiv32: For all odd a, b, 32 ∤ Q4(a,b) = a^4 + 7a^3b + 20a^2b^2 + 19ab^3 + b^4.
       (Caps v_2(j_13(a/b)) <= 12 globally, eliminating X_0(13) whenever 8 | x!)
    4. x0_13_2adic_Q4_v2_in_2_4: For all odd a, b, Q4(a,b) % 16 = 0 ∨ Q4(a,b) % 8 = 4
       (i.e. v_2(Q4(a,b)) ∈ {2, 4}, NEVER 1, 3, or >= 5, closing X_0(13) for ALL v_2(x) = 1!).
    5. x0_13_2adic_Q4_v2_eq_2_imp_sum_mod4: For all odd a, b, Q4(a,b) % 8 = 4 → (a + b) % 4 = 0.
    6. x0_13_2adic_P2_v2_eq_3: For all odd a, b with (a + b) % 4 = 0, 8 | P_2(a,b) and 16 ∤ P_2(a,b)
       (i.e. v_2(P_2(a,b)) = 3 exactly, forcing v_2(j_13(a/b) - 1728) ODD, closing X_0(13) for ALL 2 | A!).
    7. twoparam_odd_sq_mod8: For all odd y and k >= 0, (y^k)^2 % 8 = 1.
    8. twoparam_div3_pow_div9: For all y with 3 | y and k >= 2, 9 | y^k.
    9. fam4_3divz_y_mod9: For x^3 + y^4 = 9*z9 with 3 ∤ y, y % 9 = 1 ∨ y % 9 = 8.
   10. beal_k3_11_132_12_forces_397: Genuine k=3 non-FLT (G_0=1) blocking prime (over Nat):
       A^11 + B^132 = C^12 forces 397 | A * B * C! (Solves Paper #1 Open Problem 3!)
   11. edagger_family_IV_integrality_and_invariants: Global minimal Level-3 Frey curve
       E^dagger_{x,y}: Y^2 + Y = X^3 + X^2 + ((x0+1)/3) X + (12*x0 - y^2 - 23)/108
       has c4 = -16*x0, c6 = 8*y^2, 27 * Delta = -((4*x0)^3 + y^4)!
   12. edddagger_family_V_integrality_and_invariants: Global minimal SEMISTABLE Level-6 curve
       E^ddagger_{x,y}: Y^2 + XY = X^3 + ((x+1)/48) X + (3*x + 2*y^2 + 1)/1728
       has c4 = -x, c6 = -y^2, 1728 * Delta = -(x^3 + y^4)!
-/

namespace Airr_8Q9A9K

/-- Theorem 8 (Solving Paper #1 Open Problem 3!):
    Genuine k = 3 Regime III-A non-FLT (G_0 = 1) blocking prime at ell = 397:
    Every integer solution to A^11 + B^132 = C^12 satisfies 397 | A * B * C!
    100% structural, ZERO Classical.choice! -/
def powModBits (bits b e m : Nat) : Nat :=
  match bits with
  | 0 => 1 % m
  | k + 1 =>
    let sq := powModBits k ((b * b) % m) (e / 2) m
    if e % 2 = 1 then (b * sq) % m else sq

def checkOrbitRange (start : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let u := start + len
    let ok := !(powModBits 9 u 36 397 == 1 && powModBits 9 ((u + 1) % 397) 33 397 == 1)
    ok && checkOrbitRange start len

def checkFermatRange (start : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => (powModBits 9 (start + len) 396 397 == 1) && checkFermatRange start len

-- Clean, zero-Mathlib algebraic helpers for polynomial identities in Int:

end Airr_8Q9A9K


