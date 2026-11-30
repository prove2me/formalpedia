-- Prove2me | Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
-- name    : APSCounting893_Main_BinaryPowerCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T10:26:01.056508+00:00
-- url     : https://prove2.me/theorems/500881ae-bde0-5497-b9c9-bca4faa6c135
-- title:
--   A shared repeated-squaring arithmetic circuit fragment
-- statement:
--   This circuit constructor implements multiplication of an existing accumulator by a binary-encoded power of an existing base. Its inputs are a least-significant-bit-first exponent word, a list of arithmetic DAG gates, and the accumulator and base wire indices.
--
--   For each exponent bit, a true bit appends a multiplication of the accumulator by the base and updates the accumulator wire. Every bit appends a square of the base by referring twice to the same existing base wire. The constructor then continues with the remaining bits. It returns the extended gate list and final accumulator index.
--
--   Shared wire references keep the number of appended gates at most twice the exponent-word length. The associated correctness theorem establishes that the output value is the initial accumulator times the initial base to the represented exponent. This is the repeated-squaring fragment used when converting sparse binary exponents to arithmetic circuits.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6 and proof of Theorem 1.3 (sparse binary exponents by repeated squaring), printed pp. 3 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
namespace APSCounting893.Main
def compileBinaryPowers {n : ℕ} : List Bool → List (ArithmeticGate n) → ℕ → ℕ →
    List (ArithmeticGate n) × ℕ
  | [],gs,a,_ => (gs,a)
  | bit::rest,gs,a,b =>
      let next := if bit then gs++[ArithmeticGate.mul a b] else gs
      let a' := if bit then gs.length else a
      compileBinaryPowers rest (next++[ArithmeticGate.mul b b]) a' next.length
end APSCounting893.Main


