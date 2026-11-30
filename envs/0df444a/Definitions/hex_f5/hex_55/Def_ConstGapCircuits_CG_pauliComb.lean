-- Prove2me | Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb
-- name    : ConstGapCircuits_CG_pauliComb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:33.656703+00:00
-- url     : https://prove2.me/theorems/f5552530-7fd8-5fdb-9476-4a3f054cbc05
-- title:
--   Pauli string multiplication and anticommutation
-- statement:
--   Combinatorics of Pauli strings on $n$ qubits, encoded as words $p\in\{0,1,2,3\}^n$ with letters $0,1,2,3$ standing for $I,X,Y,Z$.
--
--   1. `letterMul a b` is the letter of the single-qubit Pauli product $\sigma_a\sigma_b$ up to phase (the Klein four-group table).
--   2. `letterAnti a b` holds when $\sigma_a$ and $\sigma_b$ anticommute, i.e. both are non-identity and distinct.
--   3. `anti p q` holds when the Pauli strings $P,Q$ anticommute, i.e. the number of sites where the letters anticommute is odd.
--   4. `pmul p q` is the phase-free product string $R$ with $PQ=\pm iR$ (or $\pm R$) letterwise.
--
--   These notions describe the $\mathfrak{su}(2)$-triangles $\{P,Q,R\}$ used in the triangle counting argument of Section 3 of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap, Section 3 (Pauli triangles)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks

namespace ConstGapCircuits.CG

/-- Phase-free product of Pauli letters, encoded I=0, X=1, Y=2, Z=3. -/
def letterMul (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

/-- Two Pauli letters anticommute iff both are non-identity and distinct. -/
def letterAnti (a b : Fin 4) : Bool := a ≠ 0 && b ≠ 0 && a ≠ b

/-- Two Pauli strings anticommute iff an odd number of positions carry anticommuting letters. -/
def anti {n : ℕ} (p q : Fin n → Fin 4) : Prop :=
  Odd (Finset.univ.filter fun i => letterAnti (p i) (q i) = true).card

/-- Phase-free product of Pauli strings. -/
def pmul {n : ℕ} (p q : Fin n → Fin 4) : Fin n → Fin 4 := fun i => letterMul (p i) (q i)

end ConstGapCircuits.CG


