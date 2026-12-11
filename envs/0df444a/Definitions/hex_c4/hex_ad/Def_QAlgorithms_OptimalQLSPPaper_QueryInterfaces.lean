-- Prove2me | Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces
-- name    : QAlgorithms_OptimalQLSPPaper_QueryInterfaces
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-10T22:48:19.807296+00:00
-- url     : https://prove2.me/theorems/c4adc389-c907-5e98-be56-103b3c6bc4e4
-- title:
--   Query interfaces: matrix-query count, Hermitian complexity, block-encoding oracle slots
-- statement:
--   Thin wrappers over the frozen `OptimalQLSP` model used by the milestones: the count of matrix-oracle calls of an oracle circuit (slots 0–3; state preparation free), the frozen solver/complexity definitions restricted to Hermitian $A$ (identical otherwise), and oracle-slot families for a block-encoding oracle alone or together with a state-preparation oracle.
--
--   Source: Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Definitions.hex_35.hex_08.Def_QAlgorithms_Defs_OptimalQLSPComplexity
import Definitions.hex_19.hex_66.Def_QAlgorithms_Defs_BlockEncoding
noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

attribute [local instance] Classical.propDecidable

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

/-- Number of matrix-oracle calls (slots `0`–`3` of `OptimalQLSP.OracleRegisters`: row locations
and values of `A` and `A†`) in an oracle circuit; inverse and controlled calls each count one, the
state-preparation slot `4` is free (arXiv:2609.35660v1, p. 1). -/
def matrixQueries {N b w : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true) I) : ℕ :=
  c.queryCount 0 + c.queryCount 1 + c.queryCount 2 + c.queryCount 3

/-- The frozen `OptimalQLSP.IsUniversalSolver` with the additional promise that `A` is Hermitian
(arXiv:2609.35660v1, §2: "we may assume `A = A†`"). Otherwise identical. -/
def IsHermitianSolver {N b w I work : ℕ} (hN : 0 < N) (d : ℕ) (kappa eps : ℝ)
    (decode : Qubits b → ℂ) (layout : Fin I ≃ Fin N × Fin work)
    (start : EuclideanSpace ℂ (Fin I)) (normalized : IsState start)
    (P : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin I))
    (budget : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ N ∧ 1 ≤ kappa ∧ 0 < eps ∧ eps < 1 ∧
    ∀ A : Matrix (Fin N) (Fin N) ℂ, ∀ hA : IsUnit A, A.IsHermitian →
    IsSparse A d → specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
    ∀ bvec : EuclideanSpace ℂ (Fin N), ∀ hb : bvec ≠ 0,
    ∀ O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
        (OptimalQLSP.OracleRegisters N b w k) ℂ,
      LinearSystemAccess.IsTwoSidedSparseAccess A d decode (O 0) (O 2) (O 1) (O 3) →
      LinearSystemAccess.IsWorkspaceStatePrep bvec (O 4) →
        OptimalQLSP.IsTraceHeraldedSolution hN A hA bvec hb
          (RetainedOracle.retainedOutput layout P O (pureDensity start) true)
          (RetainedOracle.retainedOutput layout P O (pureDensity start) false) eps ∧
        RetainedOracle.worstCaseQueries P O (fun k => if k = 4 then 0 else 1) (pureDensity start)
          ≤ budget

/-- The frozen `OptimalQLSP.queryComplexity` restricted to Hermitian instances. -/
def hermitianQueryComplexity (d : ℕ) (kappa eps : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ⨆ hN : 0 < N, ⨆ _hd : d ≤ N, ⨆ b : ℕ, ⨆ w : ℕ, ⨆ decode : Qubits b → ℂ,
    sInf {q : ℝ≥0∞ | ∃ budget : ℕ, q = budget ∧ ∃ I work : ℕ,
      ∃ layout : Fin I ≃ Fin N × Fin work, ∃ start : EuclideanSpace ℂ (Fin I),
      ∃ normalized : IsState start,
      ∃ P : RetainedOracle.QueryProgram (OptimalQLSP.OracleRegisters N b w) (fun _ => true) (Fin I),
        IsHermitianSolver hN d kappa eps decode layout start normalized P budget}

/-- A single oracle slot holding a unitary on an `a`-qubit ancilla times an `n`-dimensional system
(a block-encoding oracle, ancilla first, as in `IsBlockEncoding`). -/
abbrev BlockSlot (a n : ℕ) : Fin 1 → Type := fun _ => Qubits a × Fin n

/-- Two oracle slots: a block-encoding oracle of an `n × n` matrix (slot `0`) and a
state-preparation oracle `Qubits (⌈log₂ n⌉ + w)` (slot `1`), as in Theorem 6
(arXiv:2609.35660v1, p. 5, citing [CAS⁺22, Theorem 11]). -/
def BlockQLSPRegs (a n w : ℕ) : Fin 2 → Type
  | 0 => Qubits a × Fin n
  | 1 => Qubits (Nat.clog 2 n + w)

instance instFintypeBlockQLSPRegs (a n w : ℕ) : (k : Fin 2) → Fintype (BlockQLSPRegs a n w k)
  | 0 => inferInstanceAs (Fintype (Qubits a × Fin n))
  | 1 => inferInstanceAs (Fintype (Qubits (Nat.clog 2 n + w)))

instance instDecEqBlockQLSPRegs (a n w : ℕ) : (k : Fin 2) → DecidableEq (BlockQLSPRegs a n w k)
  | 0 => inferInstanceAs (DecidableEq (Qubits a × Fin n))
  | 1 => inferInstanceAs (DecidableEq (Qubits (Nat.clog 2 n + w)))

/-- The all-zero ancilla string. -/
def zeroAnc (a : ℕ) : Qubits a := fun _ => false

end QAlgorithms.OptimalQLSPPaper


