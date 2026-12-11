-- Prove2me | Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G
-- name    : SrgSedentarinessCore_82691G
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T08:27:33.938847+00:00
-- url     : https://prove2.me/theorems/37290130-ea2a-5a08-84b1-7c35457cd8c3
-- title:
--   Core Lean 4 Definitions for Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and E
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds** (`ARR-2026-0TA2AHZ1PZ82691G`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SrgSedentarinessCore.lean` ([AIRR.SCIENCE record `ARR-2026-0TA2AHZ1PZ82691G`](https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean (definitions)

/-
  SrgSedentarinessCore.lean
  Frontier F39 (ARR-2026-0TA2AHZ1PZ82691G) — Standalone Constructive Lean 4.36.0 Core

  Zero Mathlib dependencies, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`.
  Compiles cleanly with `lean -DwarningAsError=true`.

  Mechanizes the algebraic, Diophantine, 2-adic parity, and rational-inequality core
  of the complete classification of vertex sedentariness for strongly regular graphs:
    1. Exact Diophantine classification of `(1 - f^2 - g^2)/(fg) in {-2, -1}` (Theorem 1.1 core).
    2. Complementary spectral trace identity, uniqueness of `r + s = -1`, exact
       1-parameter classification of all `|f - g| = 1` primitive integral SRGs
       (`g = 2*r*(r+1)`, `n = 4*r^2 + 4*r + 2`), and the universal 2-adic parity
       obstruction eliminating all unit-circle roots (Theorem 1.2(a) core).
    3. Imprimitive cocktail-party parity dichotomy (`K_{t x 2}`), integral conference
       positivity margin (`m^2 - 1 >= 2*m + 2`), and exact rational certificates for
       Family III (`|f - g| = 1`) and odd cocktail-party bounds (Theorem 1.3 core).
    4. Zero-axiom `rfl` kernel certificates on 9 landmark SRGs + constructive sporadic
       non-Cayley SRG certificates (Hoffman-Singleton, Higman-Sims, McLaughlin).
-/

namespace AirrF39SrgSedentariness

/-! ### Part 1: Monic-Trinomial Diophantine Classification (Theorem 1.1 Core) -/

/-! ### Part 2: Exact Primitive Integral SRG `|f - g| = 1` Rigidity & 2-Adic Obstruction (Theorem 1.2(a) Core) -/

/-! ### Part 3: Imprimitive & Quantitative Spectral Lower Bound Core (Theorem 1.2(b) & 1.3 Core) -/

/-! ### Part 4: Zero-Axiom `rfl` Kernel Certificates on 9 Landmark SRGs + Sporadic Non-Cayley SRGs -/

/-- Pure `Nat` decidable check (with `s = -sNeg`, `sNeg > 0`): verifies
    `1 + f + g = n`, `k + f*r = g*sNeg`, `k^2 + f*r^2 + g*sNeg^2 = n*k`, and checks
    whether Theorem 1.1's unit-circle root conditions fail (true = sedentary, false = non-sedentary). -/
def isSedentaryIntegralSrgNat (n k f g r sNeg : Nat) : Bool :=
  let a : Nat := r + sNeg
  let b : Nat := k + sNeg
  let d : Nat := Nat.gcd a b
  let ap : Nat := a / d
  let bp : Nat := b / d
  let sumOk : Bool := 1 + f + g == n
  let trace1 : Bool := k + f * r == g * sNeg
  let trace2 : Bool := k * k + f * r * r + g * sNeg * sNeg == n * k
  let case1 : Bool := f == 1 && g == 1 && (ap + bp) % 3 == 0
  let case2 : Bool := g == f + 1 && ap % 2 == 1 && bp % 2 == 1
  let case3 : Bool := f == g + 1 && ap % 2 == 1 && bp % 2 == 0
  sumOk && trace1 && trace2 && !(case1 || case2 || case3)

end AirrF39SrgSedentariness

/-! ### Exhaustive Axiom Audit (0 `Classical.choice`, 0 `sorryAx`, 0 `Lean.ofReduceBool`) -/


