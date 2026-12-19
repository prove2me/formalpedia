-- Prove2me | Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump
-- name    : AirrW2CliffordJump
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:42:59.627417+00:00
-- url     : https://prove2.me/theorems/299c6627-8349-523c-ba29-fe1bbb031864
-- title:
--   $n$-Qubit Pauli Group $\mathcal{P}_n$, Clifford Hierarchy $\mathcal{C}_k(n)$, and Controlled Unitary $CU$
-- statement:
--   Direct matrix definitions on `Matrix (Fin (2^n)) (Fin (2^n)) ℂ`: unitary matrices `IsUnitary`, the $n$-qubit Pauli group `IsPauli n`, the recursive Clifford hierarchy `InClifford n k U`, and controlled gates `ctrlGate U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-4Z1A3S8MS68DYT0X`](https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4Z1A3S8MS68DYT0X, https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-4Z1A3S8MS68DYT0X)
  Sharp Boundedness Phase Transition for Controlled Gates in the Clifford Hierarchy
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

namespace AirrW2CliffordJump

open Matrix

/-- Unitary `N × N` complex matrix (`Uᴴ * U = 1`). -/
def IsUnitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Uᴴ * U = 1

/-- Single-qubit Pauli matrices `I, X, Y, Z` indexed by `Fin 4`. -/
noncomputable def pauli1 (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | _ => !![1, 0; 0, -1]

/-- Entrywise `n`-qubit tensor product of single-qubit Paulis specified by `spec : Fin n → Fin 4`,
    indexed by bit-unpacking `Fin (2^n)`. -/
noncomputable def pauliTensor {n : ℕ} (spec : Fin n → Fin 4) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c =>
    ∏ j : Fin n,
      pauli1 (spec j) ⟨(r.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩
                      ⟨(c.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Valid Pauli phase factor `ph ∈ {1, -1, i, -i}`. -/
def IsPauliPhase (ph : ℂ) : Prop :=
  ph = 1 ∨ ph = -1 ∨ ph = Complex.I ∨ ph = -Complex.I

/-- Membership in the `n`-qubit Pauli group `P_n`. -/
def IsPauli (n : ℕ) (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∃ (ph : ℂ) (spec : Fin n → Fin 4), IsPauliPhase ph ∧ P = ph • pauliTensor spec

/-- Recursive definition of the `k`-th level `C_k(n)` of the `n`-qubit Clifford hierarchy:
    `C_1(n) = P_n`, and `C_{k+1}(n) = {U ∈ U(2^n) : ∀ P ∈ P_n, U P Uᴴ ∈ C_k(n)}`. -/
def InClifford (n : ℕ) : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → Prop
  | 0, _ => False
  | 1, U => IsPauli n U
  | k + 2, U => IsUnitary U ∧ ∀ P, IsPauli n P → InClifford n (k + 1) (U * P * Uᴴ)

/-- Controlled unitary gate `CU = |0⟩⟨0| ⊗ I_{2^n} + |1⟩⟨1| ⊗ U ∈ U(2^(n+1))`. -/
def ctrlGate {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  Matrix.of fun r c =>
    if hr : r.val < 2 ^ n then
      if hc : c.val < 2 ^ n then
        if r.val = c.val then 1 else 0
      else 0
    else
      if hc : c.val < 2 ^ n then 0
      else
        U ⟨r.val - 2 ^ n, by have h := r.isLt; have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n; omega⟩
          ⟨c.val - 2 ^ n, by have h := c.isLt; have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n; omega⟩

end AirrW2CliffordJump


