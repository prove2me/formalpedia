-- Prove2me | Definitions.hex_34.hex_e1.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlipB
-- name    : NetworkEquilibriumCLS_LinearNash_CircuitFlipB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:04:39.285984+00:00
-- url     : https://prove2.me/theorems/34e1da3d-4716-47ea-b711-deee6af2bd09
-- title:
--   Circuit-Flip on circuits with at least as many gates as inputs
-- statement:
--   **Circuit-Flip (maximization version), size-bounded instances.** This is the problem `circuitFlipSearch` (Johnson, Papadimitriou and Yannakakis, *How easy is local search?*, 1988) restricted to circuits $C$ whose number of gates is at least the number $n$ of inputs.
--
--   An instance is the code $\mathrm{enc}(C)$ of a feedback-free Boolean circuit $C$ with AND, OR and NOT gates, $n$ inputs and $m$ output wires, such that
--
--   $$n\le |\mathrm{gates}(C)|.$$
--
--   An answer is an input $s\in\{0,1\}^n$ whose output value, read as the binary number $\mathrm{val}(C(s))=\sum_{j<m}2^j\,C(s)_j$, is at least the value of every input obtained from $s$ by flipping one bit:
--
--   $$\mathrm{val}(C(s\oplus e_i))\le \mathrm{val}(C(s))\qquad(0\le i<n).$$
--
--   In JPY88 the size of a circuit counts its input nodes, so an instance always has size at least $n$. The platform's encoding `encCircuit` writes $n$ in binary, so without the bound $n\le|\mathrm{gates}(C)|$ an instance of length $O(\log n)$ could have answers of length $n$. Every polynomial-time search reduction from Circuit-Flip to a problem whose answers are no longer than its instances is then impossible. The bound restores the convention of the source: answers have length at most the instance length.
--
--   **Formalization Note** The instance predicate and the answer predicate repeat the well-formedness condition `FlipCircuitWF` and the bound, so an answer certifies its own instance.
-- source:
--   D. S. Johnson, C. H. Papadimitriou, M. Yannakakis, How easy is local search?, J. Comput. System Sci. 37 (1988) 79-100, Section 4 (Circuit Flip), Theorem 1, pp.86-87; T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, Paderborn 2012, Definition 4.4.1 (CIRCUIT FLIP), p.97

import Mathlib
import Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip

namespace NetworkEquilibriumCLS.LinearNash

open ConstrSOSP

/-- **Circuit-Flip with size at least the number of inputs**: the instances of `circuitFlipSearch`
whose circuit has at least as many gates as inputs, `C.n ≤ C.gates.length`. -/
def circuitFlipBSearch : TetrisHard.Rows.SearchProblem where
  valid x := ∃ C : Circuit, FlipCircuitWF C ∧ C.n ≤ C.gates.length ∧ x = encCircuit C
  answer x s := ∃ C : Circuit, FlipCircuitWF C ∧ C.n ≤ C.gates.length ∧ x = encCircuit C ∧
    s.length = C.n ∧ ∀ i < C.n, bitsVal (C.eval (flipBit s i)) ≤ bitsVal (C.eval s)

end NetworkEquilibriumCLS.LinearNash


