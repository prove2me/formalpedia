-- Prove2me | Definitions.hex_61.hex_05.Def_EisertEntQIT_ClassicalInfo_Distillable
-- name    : EisertEntQIT_ClassicalInfo_Distillable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:37.701438+00:00
-- url     : https://prove2.me/theorems/61059810-ba2b-59ae-befa-a9e9b5f47caf
-- title:
--   LOCC and one-way LOCC generalized measurements; distillable rates and the one-way distillable entanglement $D_\rightarrow$ (footnote 2, Eqs. (2.6)–(2.7))
-- statement:
--   **LOCC generalized measurements** (§1.2.3, p. 14): finitely many rounds; in each round one party applies a local generalized measurement (Kraus operators $E_{ij}$ from its current space to a new one, $\sum_{i,j}E_{ij}^\dagger E_{ij}=1$, outcome $i$), announces the outcome, and the protocol continues with an outcome-dependent protocol; at the end both parties hold $\mathbb C^{d_i}$ for the final outcome $i$, and the unnormalized output is $T_i(X)$. In the **one-way** class (communication from Alice to Bob only, p. 101), Alice may not act after Bob has acted.
--
--   **Distillable entanglement** (footnote 2, p. 22): $D$ is a distillable rate of $\sigma$ for a class $\mathcal C$ if there are measurements $T^{(j)}$ of the class on $\sigma^{\otimes n_j}$, $n_j\to\infty$, with outcome probabilities $p_i^{(j)}=\operatorname{tr}[T^{(j)}_i(\sigma^{\otimes n_j})]$ and fidelities $F^{(j)}_i$ of the outcome states with the maximally entangled state of $\mathcal H^{(j)}_i\otimes\mathcal H^{(j)}_i$ such that
--   $$\frac1{n_j}\sum_ip^{(j)}_i\log_2\dim\mathcal H^{(j)}_i\to D\quad(2.6),\qquad \frac1{n_j}\sum_ip^{(j)}_i(1-F^{(j)}_i)\log_2\dim\mathcal H^{(j)}_i\to0\quad(2.7).$$
--   $D_\rightarrow(\sigma)$, the distillable entanglement for one-way LOCC, is the maximal such $D$ for the one-way class, written as a supremum in `EReal`. ($D_\leftrightarrow(\sigma)$, the two-way LOCC case, is the shared `EisertEntQIT.ModifiedREE.distillableLOCC`.)
--
--   **Formalization Note** The fidelity is taken with $|\psi_d\rangle=d^{-1/2}\sum_k|k\rangle|k\rangle$; any other maximally entangled reference state is reached by a local unitary, which both classes contain. The book's "maximum number" is written as a supremum. With `twoWay = true` the protocol class has the same body as the shared `EisertEntQIT.ModifiedREE.IsLOCCMeasurement`; this module adds the one-way flag.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, footnote 2 and Eqs. (2.6)–(2.7), p. 22; one-way class p. 101

import Mathlib
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic
import Definitions.hex_f9.hex_2a.Def_EisertEntQIT_ModifiedREE_Distillable

/-!
# LOCC and one-way LOCC generalized measurements; the distillable entanglements `D↔` and `D→`

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §2.2.2, footnote 2,
p. 22 (PDF 32), with the class `C` of LOCC operations (§1.2.3, p. 14, PDF 24) and the one-way class
("local operations with classical communication from Alice to Bob", p. 101, PDF 111).

* `IsLOCCProtocol twoWay act ι d T`: a generalized measurement implemented by finitely many rounds
  of local operations and classical communication, outcome set `ι`; outcome `i` leaves the parties
  with the unnormalized operator `T i (X)` on `H_i ⊗ H_i = ℂ^{d i} ⊗ ℂ^{d i}`. In each round one
  party applies a local generalized measurement (Kraus operators `E i j` from its current space to
  a new one, `∑_{i,j} E_{ij}† E_{ij} = 1`, outcome `i`), announces `i`, and the protocol continues
  with an outcome-dependent protocol. The flag `act` records whether Alice may still act. With
  `twoWay = true` both parties act in any order (LOCC); with `twoWay = false` Alice can no longer
  act once Bob has acted, so all communication runs from Alice to Bob (one-way LOCC).
* `IsDistillableRate twoWay σ D`: there are `n_j → ∞` and such measurements on `σ^{⊗ n_j}` with
  outcome probabilities `p_i^{(j)} = tr[T_i^{(j)}(σ^{⊗ n_j})]` and fidelities `F_i^{(j)}` with the
  maximally entangled state of `H_i ⊗ H_i`, such that `(1/n_j) ∑_i p_i log₂ dim H_i → D` (2.6) and
  `(1/n_j) ∑_i p_i (1 − F_i) log₂ dim H_i → 0` (2.7).
* `distillableLOCC σ = D↔(σ)` and `distillableOneWay σ = D→(σ)`: the maximal such `D`, written as
  a supremum in `EReal`.
-/

namespace EisertEntQIT.ClassicalInfo

open Filter Topology

/-- Finite-round (one-way or two-way) LOCC generalized measurements with outcome set `ι` and
output `ℂ^{d i} ⊗ ℂ^{d i}` for outcome `i` (unnormalized output `T i X`). The index `act` says
whether Alice may still act; it is reset to `false` by a round of Bob when `twoWay = false`. -/
inductive IsLOCCProtocol (twoWay : Bool) : Bool → {α β : Type} → [Fintype α] → [DecidableEq α] →
    [Fintype β] → [DecidableEq β] → (ι : Type) → [Fintype ι] → (d : ι → ℕ) →
    ((i : ι) → Matrix (α × β) (α × β) ℂ →
      Matrix (Fin (d i) × Fin (d i)) (Fin (d i) × Fin (d i)) ℂ) → Prop
  /-- Stop: both parties hold `ℂ^c`; a single outcome, the state is kept. -/
  | stop (act : Bool) (c : ℕ) :
      IsLOCCProtocol twoWay act (α := Fin c) (β := Fin c) PUnit (fun _ => c)
        (fun _ (X : Matrix (Fin c × Fin c) (Fin c × Fin c) ℂ) => X)
  /-- Alice (if she may still act) measures with Kraus operators `E i j : H_A → H_A'` (outcome
  `i`), announces `i`, and the protocol continues with `next i`. -/
  | alice {α β α' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype α']
      [DecidableEq α'] {k m : ℕ} (E : Fin k → Fin m → Matrix α' α ℂ)
      (complete : ∑ i, ∑ j, (E i j).conjTranspose * E i j = 1)
      (ι : Fin k → Type) [∀ i, Fintype (ι i)] (d : (i : Fin k) → ι i → ℕ)
      (next : (i : Fin k) → (l : ι i) → Matrix (α' × β) (α' × β) ℂ →
        Matrix (Fin (d i l) × Fin (d i l)) (Fin (d i l) × Fin (d i l)) ℂ)
      (valid : ∀ i, IsLOCCProtocol twoWay true (ι i) (d i) (next i)) :
      IsLOCCProtocol twoWay true (α := α) (β := β) (Σ i, ι i) (fun p => d p.1 p.2)
        (fun p (X : Matrix (α × β) (α × β) ℂ) => next p.1 p.2
          (∑ j, (Matrix.kroneckerMap (· * ·) (E p.1 j) (1 : Matrix β β ℂ) * X *
            (Matrix.kroneckerMap (· * ·) (E p.1 j) (1 : Matrix β β ℂ)).conjTranspose :
              Matrix (α' × β) (α' × β) ℂ)))
  /-- Bob measures with Kraus operators `E i j : H_B → H_B'` (outcome `i`), announces `i`, and the
  protocol continues with `next i`; in the one-way case Alice may not act afterwards. -/
  | bob {act : Bool} {α β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      [Fintype β'] [DecidableEq β'] {k m : ℕ} (E : Fin k → Fin m → Matrix β' β ℂ)
      (complete : ∑ i, ∑ j, (E i j).conjTranspose * E i j = 1)
      (ι : Fin k → Type) [∀ i, Fintype (ι i)] (d : (i : Fin k) → ι i → ℕ)
      (next : (i : Fin k) → (l : ι i) → Matrix (α × β') (α × β') ℂ →
        Matrix (Fin (d i l) × Fin (d i l)) (Fin (d i l) × Fin (d i l)) ℂ)
      (valid : ∀ i, IsLOCCProtocol twoWay (act && twoWay) (ι i) (d i) (next i)) :
      IsLOCCProtocol twoWay act (α := α) (β := β) (Σ i, ι i) (fun p => d p.1 p.2)
        (fun p (X : Matrix (α × β) (α × β) ℂ) => next p.1 p.2
          (∑ j, (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (E p.1 j) * X *
            (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (E p.1 j)).conjTranspose :
              Matrix (α × β') (α × β') ℂ)))

/-- `D` is a distillable rate of `σ` in the sense of footnote 2, Eqs. (2.6)–(2.7), for the class
of LOCC (`twoWay = true`) or one-way LOCC (`twoWay = false`) measurements: there are `n_j → ∞` and
measurements `T^{(j)}` of the class on `σ^{⊗ n_j}` with
`(1/n_j) ∑_i p_i^{(j)} log₂ dim H_i^{(j)} → D` and
`(1/n_j) ∑_i p_i^{(j)} (1 − F_i^{(j)}) log₂ dim H_i^{(j)} → 0`, where
`p_i^{(j)} = tr[T_i^{(j)}(σ^{⊗ n_j})]` and `p_i^{(j)} F_i^{(j)} = ⟨ψ|T_i^{(j)}(σ^{⊗ n_j})|ψ⟩`. -/
def IsDistillableRate (twoWay : Bool) {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (σ : Matrix (α × β) (α × β) ℂ) (D : ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (d : (j : ℕ) → ι j → ℕ)
    (T : (j : ℕ) → (i : ι j) →
      Matrix ((Fin (n j) → α) × (Fin (n j) → β)) ((Fin (n j) → α) × (Fin (n j) → β)) ℂ →
        Matrix (Fin (d j i) × Fin (d j i)) (Fin (d j i) × Fin (d j i)) ℂ),
    (∀ j, IsLOCCProtocol twoWay true (ι j) (d j) (T j)) ∧
    Tendsto n atTop atTop ∧
    Tendsto (fun j => ((n j : ℝ))⁻¹ *
      ∑ i, (T j i (EisertEntQIT.ModifiedREE.nCopies σ (n j))).trace.re * Real.logb 2 (d j i)) atTop (𝓝 D) ∧
    Tendsto (fun j => ((n j : ℝ))⁻¹ *
      ∑ i, ((T j i (EisertEntQIT.ModifiedREE.nCopies σ (n j))).trace.re - EisertEntQIT.ModifiedREE.maxEntOverlap (T j i (EisertEntQIT.ModifiedREE.nCopies σ (n j)))) *
        Real.logb 2 (d j i)) atTop (𝓝 0)

/-- **One-way distillable entanglement** `D→(σ)` (p. 90, PDF 100, and p. 101, PDF 111: "the
distillable entanglement of ρ with respect to one-local operations with classical communication
from Alice to Bob"): footnote 2 for the class of one-way LOCC measurements. -/
noncomputable def distillableOneWay {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (σ : Matrix (α × β) (α × β) ℂ) : EReal :=
  ⨆ (D : ℝ) (_ : IsDistillableRate false σ D), (D : EReal)

end EisertEntQIT.ClassicalInfo


