-- Prove2me | Definitions.hex_39.hex_50.Def_NetworkEquilibriumCLS_LinearNash_CircuitFlip
-- name    : NetworkEquilibriumCLS_LinearNash_CircuitFlip
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:10:55.127704+00:00
-- url     : https://prove2.me/theorems/3950f79a-bf0c-43b0-a943-bb9493dc3063
-- title:
--   Circuit-Flip (MAXFLIP) local search problem
-- statement:
--   **Circuit-Flip** (Johnson, Papadimitriou & Yannakakis, *How easy is local search?*, JCSS 37 (1988), §3, p.86, problem FLIP / MAXFLIP; maximization form as stated in Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos & Skoulakis, *Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games*, arXiv:1911.08704v2, §4, p.10).
--
--   An instance is a feedback-free Boolean circuit $C$ with $n$ inputs and $m$ outputs built from $\wedge$, $\vee$ (fan-in 2) and $\neg$ (fan-in 1) gates. The value of an input string $s\in\{0,1\}^n$ is the integer named by the output string,
--   $$C(s)=\sum_{j=0}^{m-1}2^j\,y_j(s),$$
--   where $y_j(s)$ is the $j$-th output bit. The neighbours of $s$ are the $n$ strings at Hamming distance one from $s$. A solution is a locally optimal input: a string $s$ with
--   $$C(s)\ \ge\ C(s^{\oplus i})\qquad\text{for every } i=0,\dots,n-1,$$
--   where $s^{\oplus i}$ is $s$ with its $i$-th bit flipped.
--
--   Circuit-Flip is the first problem shown PLS-complete (JPY88, Theorem 1), and it is the starting point of the PLS-hardness reductions to Max-Cut (Schäffer–Yannakakis 1991) and Node-Max-Cut (FKLMPS, Theorem 4).
--
--   **Formalization Note** Circuits are the public `ConstrSOSP.Circuit` (wires $0,\dots,n-1$ are inputs, gate $k$ writes wire $n+k$), evaluated by `ConstrSOSP.Circuit.eval` and encoded by `ConstrSOSP.encCircuit`. `FlipCircuitWF` asks that every gate read earlier wires and every output wire exist; unlike `Circuit.WF`, the number of outputs is arbitrary. Bit lists are read least significant bit first (`bitsVal`); `flipBit s i` flips bit $i$. JPY88 state FLIP as a minimization problem and note that FLIP and MAXFLIP are equivalent (p.86); the maximization form is used here, as in FKLMPS.
-- source:
--   Johnson, Papadimitriou, Yannakakis, How easy is local search?, JCSS 37 (1988) 79-100, Section 3, p.86 (FLIP, MAXFLIP, Theorem 1); Fotakis et al., arXiv:1911.08704v2, Section 4, p.10 (Circuit-Flip, maximization form)

import Mathlib
import Definitions.hex_e2.hex_72.Def_TetrisHard_Rows_Search
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit

namespace NetworkEquilibriumCLS.LinearNash

open ConstrSOSP

/-- A feedback-free circuit with `C.n` inputs and any number of outputs: gate `k` reads only
wires `< C.n + k`, and every output wire exists. -/
def FlipCircuitWF (C : Circuit) : Prop :=
  (∀ k (hk : k < C.gates.length),
    match C.gates[k] with
    | Gate.andG i j => i < C.n + k ∧ j < C.n + k
    | Gate.orG i j => i < C.n + k ∧ j < C.n + k
    | Gate.notG i => i < C.n + k) ∧
  ∀ o ∈ C.outs, o < C.n + C.gates.length

/-- The integer `Σⱼ 2ʲ yⱼ` named by the bit list `y₀ y₁ …` (least significant first). -/
def bitsVal (y : List Bool) : ℕ :=
  y.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0

/-- The bit list `s` with its `i`-th bit flipped. -/
def flipBit (s : List Bool) (i : ℕ) : List Bool :=
  s.mapIdx (fun j b => if j = i then !b else b)

/-- **Circuit-Flip** (maximization version). Instance: the code `encCircuit C` of a feedback-free
circuit. Answer: an input `s` of length `C.n` whose circuit value `bitsVal (C.eval s)` is at least
the value of every input obtained from `s` by flipping one bit. -/
def circuitFlipSearch : TetrisHard.Rows.SearchProblem where
  valid x := ∃ C : Circuit, FlipCircuitWF C ∧ x = encCircuit C
  answer x s := ∃ C : Circuit, FlipCircuitWF C ∧ x = encCircuit C ∧ s.length = C.n ∧
    ∀ i < C.n, bitsVal (C.eval (flipBit s i)) ≤ bitsVal (C.eval s)

end NetworkEquilibriumCLS.LinearNash


