-- Prove2me | Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
-- name    : CovariantQECGeometry_9BFTV5
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T04:47:38.757484+00:00
-- url     : https://prove2.me/theorems/d1b2efb0-67e8-5dbf-9ea7-395aa5f6e9f3
-- title:
--   Core Lean 4 Definitions for Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CovariantQECGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-79JHQ5H88Q9BFTV5`](https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean (definitions)

/-
  CovariantQECGeometry.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of 26 substantive algebraic,
  combinatorial, inductive list-level, finite-dimensional matrix/partial-trace,
  and uniform sum-of-squares certificates for:
  "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry".

  Zero `sorry`, zero external dependencies, core axioms only, compiled with
  `-DwarningAsError=true`. Every exported theorem is audited 1:1 in AuditAxioms.lean.
-/

namespace CovariantQECGeometry

/-! ### Helper recursive definitions (zero-Mathlib) -/

def sumProd : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => a * b + sumProd xs

def sumSqFst : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: xs => a * a + sumSqFst xs

def sumSqSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: xs => b * b + sumSqSnd xs

def sumSqAdd : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => (a + b) * (a + b) + sumSqAdd xs

def intAbs (b : Int) : Int :=
  if 0 ≤ b then b else -b

def sumAbsSnd : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: xs => intAbs b + sumAbsSnd xs

def allBoundedFst (M : Int) : List (Int × Int) → Prop
  | [] => True
  | (a, _) :: xs => -M ≤ a ∧ a ≤ M ∧ allBoundedFst M xs

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-! ### Section 1: Exact Non-Asymptotic Eastin-Knill & Catalan-Orbit Phase Diagram (Theorem 2.1) -/

/-! ### Section 2: Exact Finite-K Barnum-Knill Petz Near-Optimality Law (Theorem 3.1) -/

/-! ### Section 3: Exact All-gamma Recovery Geometry on the 4-Qubit LNCY Code (Theorem 4.1) -/

/-- 18. Exhaustive Fin 16 basis partition and orthogonality of the 11-Kraus CPTP decoder R_LNCY:
    every computational basis state i : Fin 16 belongs to a unique syndrome sector (0..3) of exact
    sizes 2 + 2 + 8 + 4 = 16, and the {0000, 1111} and {0011, 1100} orthogonal basis pairs have
    identically vanishing inner products for every g : Int. -/
def lncySector (i : Fin 16) : Fin 4 :=
  match i.val with
  | 0 | 15 => 0
  | 3 | 12 => 1
  | 7 | 11 | 13 | 14 | 4 | 8 | 1 | 2 => 2
  | _ => 3

/-! ### Section 4: Exact Nonlinear Minkowski L^2 Worst-Case-vs.-Entanglement Law (Theorem 5.1) -/

/-! ### Section 5: Catalytic & Reference-Frame-Assisted U(1)-Covariant QEC (Theorem 6.1) -/

/-- 26. Exhaustive Fin 4 Knill-Laflamme partial-trace verification of the 4-qubit constant-weight
    exact erasure code |A_0> = (|0011> + |1100>)/sqrt(2), |A_1> = (|0101> + |1010>)/sqrt(2):
    for EVERY erasure site s : Fin 4 and basis entries b1, b2 : Fin 2, the 2x-scaled single-qubit
    reduced matrix Tr_{bar{s}}(|A_x><A_y|) equals delta_{x,y} * I_2 identically. -/
def codeA (x : Fin 2) (idx : Fin 16) : Int :=
  if x.val == 0 then
    if idx.val == 3 || idx.val == 12 then 1 else 0
  else
    if idx.val == 5 || idx.val == 10 then 1 else 0

def reducedEntry4 (x y : Fin 2) (site : Fin 4) (b1 b2 : Fin 2) : Int :=
  let shift := 3 - site.val
  (List.finRange 16).foldl (fun acc idx =>
    if ((idx.val >>> shift) &&& 1) == b1.val then
      let rest := idx.val &&& (15 - (1 <<< shift))
      let idx2Val := rest ||| (b2.val <<< shift)
      if h : idx2Val < 16 then
        acc + codeA x idx * codeA y ⟨idx2Val, h⟩
      else acc
    else acc) 0

end CovariantQECGeometry


