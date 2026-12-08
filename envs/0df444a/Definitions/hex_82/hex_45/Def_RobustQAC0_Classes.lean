-- Prove2me | Definitions.hex_82.hex_45.Def_RobustQAC0_Classes
-- name    : RobustQAC0_Classes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:34.885487+00:00
-- url     : https://prove2.me/theorems/824575a2-3b6e-5f5b-9227-65d1cd6958e1
-- title:
--   EQAC0, BQAC0 and EQAC0 $\circ$ NC0
-- statement:
--   **EQAC0** is the set of languages $L$ exactly decided by constant-depth polynomial-size QAC circuits: there are $D,c$ such that for every $N$ some QAC circuit on $N+a+1$ qubits ($N$ inputs, $a$ zero-initialized ancillas, the output last) has depth at most $D$ and size (gates plus qubits) at most $c(N+1)^c$ and exactly decides $L_N$.
--
--   **BQAC0** is the same with error at most $1/3$: on every input $x$ of length $N$ the output qubit measures to $L_N(x)$ with probability at least $2/3$.
--
--   **EQAC0 $\circ$ NC0** is the set of Boolean function families $f=g\circ h$ with $h$ an NC0 map of polynomial output length $q(N)$ and $g$ a language in EQAC0, i.e. $f_N(x)=g_{q(N)}(h_N(x))$ for all $N$ and $x$.
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Section 2, p. 7

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
import Definitions.hex_26.hex_c1.Def_RobustQAC0_BoolCircuit

/-!
# EQAC0 and EQAC0 ∘ NC0

Grier, Morris, Wu, *The Robustness of QAC⁰*, arXiv:2610.02154v1, Section 2, p. 7.

* EQAC0 is the set of languages exactly decided by constant-depth polynomial-size QAC circuits
  (arbitrary single-qubit unitaries and generalized Toffoli gates, `RobustQAC0.qacGates`):
  one depth bound `D` and one polynomial `c (N + 1)^c` for every input length `N`
  (non-uniform). The circuit for length `N` has `N` input qubits, `a` ancillas and one output
  qubit; the number of ancillas is bounded by the size, since the size counts the qubits.
* BQAC0 (p. 7) is the same with error at most `1/3` (the output qubit reads `L_N(x)` with
  probability at least `2/3`); no planned result uses it, it completes the definitions of p. 7.
* `EQAC0 ∘ NC0` (p. 7): Boolean function families `f = g ∘ h` with `h` an NC0 map of polynomial
  output length and `g` computable in EQAC0 (a language in EQAC0, applied at length `q(N)`).
-/

namespace RobustQAC0

open QAlgorithms

/-- **EQAC0** (p. 7): `L` is exactly decided by a family of QAC circuits of depth `≤ D` and size
`≤ c (N + 1)^c` (gates plus qubits), with `a` zero-initialized ancillas and the output on the
last qubit. -/
def InEQAC0 (L : Language) : Prop :=
  ∃ D c : ℕ, ∀ N : ℕ, ∃ (a : ℕ) (C : LCircuit qacGates (N + a + 1)),
    C.depth ≤ D ∧ C.size ≤ c * (N + 1) ^ c ∧ ExactlyDecides a C.unitary (L N)

/-- **BQAC0** (p. 7): `L` is decided with error at most `1/3` by a family of QAC circuits of
depth `≤ D` and size `≤ c (N + 1)^c` (gates plus qubits): for every input `x` of length `N`, the
last qubit of `C|x⟩|0^a⟩|0⟩` measures to `L_N(x)` with probability at least `2/3`. -/
def InBQAC0 (L : Language) : Prop :=
  ∃ D c : ℕ, ∀ N : ℕ, ∃ (a : ℕ) (C : LCircuit qacGates (N + a + 1)),
    C.depth ≤ D ∧ C.size ≤ c * (N + 1) ^ c ∧
      ∀ x : Qubits N, 2 / 3 ≤ outProb a 1 C.unitary x (fun _ => L N x)

/-- **EQAC0 ∘ NC0** (p. 7): `f = g ∘ h` with `h = (h_N : {0,1}^N → {0,1}^{q(N)})` an NC0 map of
polynomial output length and `g` a language in EQAC0, i.e. `f_N(x) = g_{q(N)}(h_N(x))`. -/
def InEQAC0CompNC0 (f : Language) : Prop :=
  ∃ (q : ℕ → ℕ) (h : (N : ℕ) → Qubits N → Qubits (q N)) (g : Language),
    IsNC0Map q h ∧ InEQAC0 g ∧ ∀ (N : ℕ) (x : Qubits N), f N x = g (q N) (h N x)

end RobustQAC0


