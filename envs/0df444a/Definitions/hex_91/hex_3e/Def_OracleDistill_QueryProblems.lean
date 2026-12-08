-- Prove2me | Definitions.hex_91.hex_3e.Def_OracleDistill_QueryProblems
-- name    : OracleDistill_QueryProblems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:41:43.791235+00:00
-- url     : https://prove2.me/theorems/913e83f8-d010-536f-9170-2bfed58588c4
-- title:
--   Boolean oracle problems, query algorithms, classical query complexity, budget and query exponents, Simon sampling and the LSN law
-- statement:
--   A query algorithm with T queries: a finite workspace, an oracle-independent initial state, unitaries U_0, …, U_T and a final POVM; its output distribution with oracle channel Λ; solving (X, R) with success probability p^s; classical access Δ ∘ O_f ∘ Δ; the classical query complexity T_C at success p^s_C as the minimum number of classical queries; c = liminf (1/n)log₂(T_C/T_Q) and q = limsup (1/n)log₂T_Q in the extended reals; one round of Simon's algorithm, the joint law of k rounds, and the LSN law (G10).
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Sec. G 1, Eq. (G1), p. 91; Sec. G 6, Eq. (G10), pp. 95-96

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

/-!
# Oracle Distillation — Boolean oracle problems, query algorithms, Simon sampling

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1: Sec. VI (PDF 18), Appendix G,
Sec. G 1, Eq. (G1) (PDF 91); Sec. G 6, Eq. (G10) (PDF 95-96).

A query algorithm with `T` queries works on the oracle register `O` and an arbitrary finite
workspace `W`: it starts in a fixed state, interleaves oracle-independent unitaries `U_0, …, U_T`
with `T` queries to the oracle channel `Λ` (acting on `O`), and measures a POVM `{M_y}_{y ∈ Y}`.
-/

noncomputable section
open Matrix Filter
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- A query algorithm with `T` queries and outputs in `Y` (Sec. G 1, PDF 91). -/
structure QueryAlg (O : Type) [Fintype O] [DecidableEq O] (Y : Type) [Fintype Y] (T : ℕ) where
  /-- the workspace (ancilla qubits) -/
  W : Type
  [instFintype : Fintype W]
  [instDecEq : DecidableEq W]
  /-- the oracle-independent initial state -/
  init : Matrix (O × W) (O × W) ℂ
  init_density : IsDensity init
  /-- the oracle-independent unitaries `U_0, …, U_T` -/
  U : Fin (T + 1) → Matrix.unitaryGroup (O × W) ℂ
  /-- the final measurement, a POVM -/
  meas : Y → Matrix (O × W) (O × W) ℂ
  meas_psd : ∀ y, (meas y).PosSemidef
  meas_sum : ∑ y, meas y = 1

attribute [instance] QueryAlg.instFintype QueryAlg.instDecEq

/-- The state after `U_t` and `t` queries to `Λ`. -/
def QueryAlg.stateAt {O Y : Type} [Fintype O] [DecidableEq O] [Fintype Y] {T : ℕ}
    (B : QueryAlg O Y T) (Λ : Superop O O) : ℕ → Matrix (O × B.W) (O × B.W) ℂ
  | 0 => conjChan (uAt B.U 0) B.init
  | t + 1 => conjChan (uAt B.U (t + 1)) (tensorMap Λ (idS B.W) (QueryAlg.stateAt B Λ t))

/-- The probability of the output `y` when the algorithm queries the oracle channel `Λ`. -/
def QueryAlg.outProb {O Y : Type} [Fintype O] [DecidableEq O] [Fintype Y] {T : ℕ}
    (B : QueryAlg O Y T) (Λ : Superop O O) (y : Y) : ℝ :=
  (B.meas y * B.stateAt Λ T).trace.re

/-- The algorithm solves the problem `(X, R)` with success probability `ps` under the access map
`access : f ↦ oracle channel` (PDF 91): for every instance `f ∈ X` its output satisfies
`(f, y) ∈ R` with probability at least `ps`. -/
def QueryAlg.Solves {n m : ℕ} {Y : Type} [Fintype Y] {T : ℕ}
    (B : QueryAlg (Bits n × Bits m) Y T)
    (access : (Bits n → Bits m) → Superop (Bits n × Bits m) (Bits n × Bits m))
    (X : Set (Bits n → Bits m)) (R : (Bits n → Bits m) → Y → Prop) (ps : ℝ) : Prop :=
  ∀ f ∈ X, ps ≤ ∑ y, if R f y then B.outProb (access f) y else 0

/-- The completely dephasing channel `Δ` in the computational basis on the index register and in
the `X` basis on the response register (Sec. G 1, PDF 91). -/
def dephIdxX (n m : ℕ) : Superop (Bits n × Bits m) (Bits n × Bits m) :=
  krausMap fun xs : Bits n × Bits m =>
    proj (ket xs.1) ⊗ₖ (hadamardN m * proj (ket xs.2) * hadamardN m)

/-- Classical query access `Δ ∘ O_f ∘ Δ` (PDF 91). -/
def classicalAccess {n m : ℕ} (f : Bits n → Bits m) : Superop (Bits n × Bits m) (Bits n × Bits m) :=
  dephIdxX n m ∘ₗ boolOracle f ∘ₗ dephIdxX n m

/-- `T` is the classical query complexity of `(X, R)` at success probability `ps` (PDF 91): some
algorithm with classical access and `T` queries solves it with success probability `ps`, and no
algorithm with fewer queries does (arbitrary workspaces and oracle-independent gates). -/
def IsClassicalQC {n m : ℕ} {Y : Type} [Fintype Y] (X : Set (Bits n → Bits m))
    (R : (Bits n → Bits m) → Y → Prop) (ps : ℝ) (T : ℕ) : Prop :=
  (∃ B : QueryAlg (Bits n × Bits m) Y T, B.Solves classicalAccess X R ps) ∧
    ∀ T' < T, ∀ B : QueryAlg (Bits n × Bits m) Y T', ¬ B.Solves classicalAccess X R ps

/-- `log₂ x` in `[-∞, +∞)`, with `log₂ x = -∞` for `x ≤ 0`. -/
def elog2 (x : ℝ) : EReal := if x ≤ 0 then ⊥ else ((Real.logb 2 x : ℝ) : EReal)

/-- The budget exponent `c = liminf_{n→∞} (1/n) log₂(T_C/T_Q)` (Eq. (G1), PDF 91). -/
def budgetExp (TC TQ : ℕ → ℕ) : EReal :=
  liminf (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * elog2 ((TC n : ℝ) / TQ n)) atTop

/-- The quantum query exponent `q = limsup_{n→∞} (1/n) log₂ T_Q` (PDF 18, 91). -/
def queryExp (TQ : ℕ → ℕ) : EReal :=
  limsup (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * elog2 (TQ n)) atTop

/-! ## Simon sampling and the LSN law (Sec. G 6, PDF 95-96) -/

/-- One round of Simon's algorithm with oracle `Λ` on `A ⊗ B = Bits n × Bits n`:
`H^{⊗n}` on `A`, one query, `H^{⊗n}` on `A`. -/
def simonRound {n : ℕ} (Λ : Superop (Bits n × Bits n) (Bits n × Bits n)) :
    Superop (Bits n × Bits n) (Bits n × Bits n) :=
  conjChan (hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) ∘ₗ Λ ∘ₗ
    conjChan (hadamardN n ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ))

/-- The initial state `|0^n⟩_A |+⟩^{⊗n}_B` of one round. -/
def simonInit (n : ℕ) : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  proj fun zw => ket (zeroB n) zw.1 * plusState n zw.2

/-- The joint probability of the outcomes `y_1, …, y_k` of the `A` measurements of `k` rounds,
each on a fresh copy of the initial state with its own query to `Λ`. -/
def simonJointProb {n : ℕ} (Λ : Superop (Bits n × Bits n) (Bits n × Bits n)) (k : ℕ)
    (ys : Fin k → Bits n) : ℝ :=
  (∑ ws : Fin k → Bits n,
    piMap (fun _ : Fin k => simonRound Λ) (piMat fun _ : Fin k => simonInit n)
      (fun i => (ys i, ws i)) (fun i => (ys i, ws i))).re

/-- The LSN law (Eq. (G10), PDF 95): `Pr[y] = (2/N)(1-τ)` if `y·s = 0 mod 2` and `(2/N)τ` if
`y·s = 1 mod 2`. -/
def lsnProb {n : ℕ} (s : Bits n) (τ : ℝ) (y : Bits n) : ℝ :=
  2 / 2 ^ n * (if dotB y s % 2 = 0 then 1 - τ else τ)

end OracleDistill


