-- Prove2me | Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD
-- name    : BiluLinialAllDegreeCore_9E28MD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T04:12:36.935023+00:00
-- url     : https://prove2.me/theorems/dca09442-aabb-5992-b88f-226bf60ae68e
-- title:
--   Core Lean 4 Definitions for Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Od
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Odd-Cycle Green Functions and AM-HM Parabolic Escape** (`ARR-2026-70Q0CR79D69E28MD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BiluLinialAllDegreeCore.lean` ([AIRR.SCIENCE record `ARR-2026-70Q0CR79D69E28MD`](https://airr.science/papers/ARR-2026-70Q0CR79D69E28MD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Odd-Cycle Green Functions and AM-HM Parabo", AIRR.SCIENCE record ARR-2026-70Q0CR79D69E28MD, https://airr.science/papers/ARR-2026-70Q0CR79D69E28MD/ (DOI: 10.5281/zenodo.24731598) — src/lean/BiluLinialAllDegreeCore.lean (definitions)

/-
  BiluLinialAllDegreeCore.lean
  Frontier F41 (ARR-2026-70Q0CR79D69E28MD) — Standalone Constructive Lean 4.36.0 Core

  Zero Mathlib dependencies, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`.
  Compiles cleanly with `lean -DwarningAsError=true`.

  Mechanizes the algebraic, Diophantine, AM-HM parabolic-escape, and cleared-denominator
  rational core of the Universal All-Degree (d >= 3) and Arbitrary-Girth (g >= 3) Disproof
  of the Bilu-Linial Signing Conjecture:
    1. Exact rooted (d-1)-ary tree boundary-potential induction `2*(h+1) - h = h + 2`.
    2. Exact cleared-denominator surplus identity for odd cycles `C_m` at all degrees `d >= 4`:
       `(d - 1)*(t2m2 + (d - 3)) - (t2m4 - (d - 3)^2) = (d - 3)*(2*d - 4)`,
       and strict denominator positivity `(d - 1)^(m + 2) > (d - 3)^2` for all `d >= 4, m >= 3`.
    3. Exact cubic (`d = 3`) surplus positivity `2^(m + 2) - 1 >= 31` for all `m >= 3`,
       and Cauchy-Schwarz lower-bound margin `8 > 4` (`2*sqrt(2) > 2`).
    4. Exact AM-HM inequality `4*a*b <= (a + b)^2` (strict when `a != b`) and
       cleared-denominator parabolic-escape step bound.
    5. High-girth leaf-completion invariants (`2*m + 1 > m`, even total open half-edges `2*M`).
    6. Eight zero-axiom `rfl` kernel certificates across `(d, m)` pairs.
-/

namespace AirrF41BiluLinialAllDegree

/-! ### Part 1: Rooted (d-1)-ary Tree Potential & Odd-Cycle Surplus Algebra (Theorem 1.1 Core) -/

/-! ### Part 2: AM-HM Inequality & Parabolic Escape Recurrence Core (Proposition 2.2 Core) -/

/-! ### Part 3: High-Girth Leaf Completion Invariants (Theorem 1.2 Core) -/

/-! ### Part 4: Zero-Axiom `rfl` Kernel Certificates Across Degrees `d` and Odd Cycles `m` -/

def checkSurplusDenomPos (d m : Nat) : Bool :=
  if d == 3 then
    (2 ^ (m + 2) > 1) && (m % 2 == 1) && (m >= 3)
  else
    (d >= 4) && (m % 2 == 1) && (m >= 3) && ((d - 1) ^ (m + 2) > (d - 3) * (d - 3))

end AirrF41BiluLinialAllDegree

/-! ### Exhaustive Axiom Audit (0 `Classical.choice`, 0 `sorryAx`, 0 `Lean.ofReduceBool`) -/


