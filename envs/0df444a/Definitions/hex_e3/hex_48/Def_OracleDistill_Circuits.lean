-- Prove2me | Definitions.hex_e3.hex_48.Def_OracleDistill_Circuits
-- name    : OracleDistill_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:19.134533+00:00
-- url     : https://prove2.me/theorems/e34840d6-368f-533d-a6ad-ca135e88f618
-- title:
--   Circuits of elementary gates with oracle queries, measurement and classical control; gate, ancilla and query counts
-- statement:
--   Circuits on k qubits built from arbitrary single- and two-qubit unitaries, raw-oracle queries on n + m distinct qubits, computational-basis measurements with classically controlled branches and sequential composition; their channel for a raw oracle Λ; the gate count (worst branch), the query count, and the channel on the oracle register implemented with a ancillas initialized in |0⟩ and discarded.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Sec. B 6, pp. 43-47

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

/-!
# Oracle Distillation — circuits of elementary gates with queries, measurements and classical control

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1, Sec. B 6 (PDF 43-47): an elementary
gate is a single-qubit or two-qubit gate; the gate complexity `G` counts elementary gates, the
ancilla complexity `A` counts ancilla qubits, all initialized in `|0⟩`. Circuits may measure a qubit
in the computational basis and branch on the outcome (classical control), and may call the raw
oracle on `n + m` chosen qubits (these calls are queries, not gates).

A circuit acts on `k` qubits; the gate count of a branching circuit is the largest number of gates
executed along any branch of classical outcomes.
-/

noncomputable section
open Matrix

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- Circuits on `k` qubits with elementary gates, raw-oracle queries on `n + m` distinct qubits,
computational-basis measurements with classical control, and sequential composition. -/
inductive Circ (n m k : ℕ) : Type
  /-- an arbitrary single-qubit unitary gate on qubit `q` -/
  | gate1 (q : Fin k) (U : Matrix.unitaryGroup Bool ℂ) : Circ n m k
  /-- an arbitrary two-qubit unitary gate on the ordered pair of distinct qubits `(q₁, q₂)` -/
  | gate2 (q₁ q₂ : Fin k) (h : q₁ ≠ q₂) (U : Matrix.unitaryGroup (Bool × Bool) ℂ) : Circ n m k
  /-- one query to the raw oracle on the qubits `pos (inl i)` (index) and `pos (inr j)` (response) -/
  | query (pos : Fin n ⊕ Fin m → Fin k) (h : Function.Injective pos) : Circ n m k
  /-- measure qubit `q` in the computational basis, then run `c₀` or `c₁` on the outcome -/
  | measure (q : Fin k) (c₀ c₁ : Circ n m k) : Circ n m k
  /-- run `c₁`, then `c₂` -/
  | seq (c₁ c₂ : Circ n m k) : Circ n m k
  /-- do nothing -/
  | skip : Circ n m k

/-- A two-qubit operator `U` on the ordered qubit pair `(q₁, q₂)` of a `k`-qubit register. -/
def onTwoQubits {k : ℕ} (q₁ q₂ : Fin k) (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (Bits k) (Bits k) ℂ :=
  fun z' z => if ∀ i, i ≠ q₁ → i ≠ q₂ → z' i = z i then U (z' q₁, z' q₂) (z q₁, z q₂) else 0

/-- The bits of `z` at the queried positions, as an oracle-register basis state. -/
def atPos {n m k : ℕ} (pos : Fin n ⊕ Fin m → Fin k) (z : Bits k) : Bits n × Bits m :=
  (fun i => z (pos (Sum.inl i)), fun j => z (pos (Sum.inr j)))

/-- A superoperator `Λ` on the oracle register applied to the qubits `pos`, identity on the others:
`(Λ ⊗ I)(|w'⟩⟨w|)` evaluated on matrix units. -/
def liftQuery {n m k : ℕ} (pos : Fin n ⊕ Fin m → Fin k)
    (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) : Superop (Bits k) (Bits k) where
  toFun X := Matrix.of fun z' z => ∑ w', ∑ w,
    if (∀ i, i ∉ Set.range pos → z' i = w' i ∧ z i = w i) then
      X w' w * Λ (single (atPos pos w') (atPos pos w) 1) (atPos pos z') (atPos pos z)
    else 0
  map_add' X Y := by
    ext; simp only [Matrix.add_apply, Matrix.of_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  map_smul' c X := by
    ext; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring

/-- The channel implemented by a circuit when its queries call the raw oracle `Λ`; a measurement
sums its two classically controlled branches. -/
def Circ.sem {n m k : ℕ} (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    Circ n m k → Superop (Bits k) (Bits k)
  | .gate1 q U => conjChan (onQubit q (U : Matrix Bool Bool ℂ))
  | .gate2 q₁ q₂ _ U => conjChan (onTwoQubits q₁ q₂ (U : Matrix (Bool × Bool) (Bool × Bool) ℂ))
  | .query pos _ => liftQuery pos Λ
  | .measure q c₀ c₁ =>
      Circ.sem Λ c₀ ∘ₗ conjChan (onQubit q (proj (ket false))) +
        Circ.sem Λ c₁ ∘ₗ conjChan (onQubit q (proj (ket true)))
  | .seq c₁ c₂ => Circ.sem Λ c₂ ∘ₗ Circ.sem Λ c₁
  | .skip => idS (Bits k)

/-- The gate complexity: elementary gates executed along the worst branch. -/
def Circ.gates {n m k : ℕ} : Circ n m k → ℕ
  | .gate1 _ _ => 1
  | .gate2 _ _ _ _ => 1
  | .query _ _ => 0
  | .measure _ c₀ c₁ => max c₀.gates c₁.gates
  | .seq c₁ c₂ => c₁.gates + c₂.gates
  | .skip => 0

/-- The number of raw-oracle queries along the worst branch. -/
def Circ.queries {n m k : ℕ} : Circ n m k → ℕ
  | .gate1 _ _ => 0
  | .gate2 _ _ _ _ => 0
  | .query _ _ => 1
  | .measure _ c₀ c₁ => max c₀.queries c₁.queries
  | .seq c₁ c₂ => c₁.queries + c₂.queries
  | .skip => 0

/-- The qubits of a circuit on `n + m + a` qubits: the `n + m` oracle-register qubits, then `a`
ancilla qubits. -/
def eData (n m a : ℕ) : Bits (n + m + a) ≃ (Bits n × Bits m) × Bits a :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr
        ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
          (Equiv.sumArrowEquivProdArrow _ _ _))
        (Equiv.refl _)))

/-- The channel on the oracle register implemented by a circuit on `n + m + a` qubits with `a`
ancilla qubits initialized in `|0⟩` and discarded at the end. -/
def Circ.implements {n m a : ℕ} (c : Circ n m (n + m + a))
    (Λ : Superop (Bits n × Bits m) (Bits n × Bits m)) :
    Superop (Bits n × Bits m) (Bits n × Bits m) :=
  ptraceRight ∘ₗ reindexChan (eData n m a) ∘ₗ c.sem Λ ∘ₗ reindexChan (eData n m a).symm ∘ₗ
    appendRight (proj (ket (zeroB a)))

end OracleDistill


