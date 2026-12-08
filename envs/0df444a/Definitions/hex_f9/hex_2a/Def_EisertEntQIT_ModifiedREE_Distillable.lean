-- Prove2me | Definitions.hex_f9.hex_2a.Def_EisertEntQIT_ModifiedREE_Distillable
-- name    : EisertEntQIT_ModifiedREE_Distillable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:05:05.496361+00:00
-- url     : https://prove2.me/theorems/f92a6f0b-f789-5f4f-b209-72692f74ebec
-- title:
--   LOCC generalized measurements and the LOCC-distillable entanglement $D_\leftrightarrow$ (footnote 2, Eqs. (2.6)–(2.7))
-- statement:
--   **LOCC-distillable entanglement** $D_\leftrightarrow$ (footnote 2, p. 22, with $C$ the class of LOCC operations, p. 14).
--
--   * An **LOCC generalized measurement** with outcome set $\iota$ maps an operator $X$ on $\mathcal H_A\otimes\mathcal H_B$ to unnormalized operators $T_i(X)$ on $\mathbb C^{d_i}\otimes\mathbb C^{d_i}$, one per outcome $i$. It is built from finitely many rounds: in a round one party applies a local generalized measurement (Kraus operators $E_{ij}$ from its current space to a new one, $\sum_{i,j}E_{ij}^\dagger E_{ij}=1$, outcome $i$), announces $i$, and the protocol continues with an outcome-dependent LOCC measurement; a protocol stops when both parties hold $\mathbb C^c$.
--   * $\sigma^{\otimes n}$ is regrouped so that Alice holds the $n$ copies of $\mathcal H_A$ and Bob those of $\mathcal H_B$.
--   * $D$ is **LOCC-distillable** from $\sigma$ if there are $n_j\to\infty$ and LOCC measurements $T^{(j)}$ on $\sigma^{\otimes n_j}$ with outcome probabilities $p_i^{(j)}=\operatorname{tr}T_i^{(j)}(\sigma^{\otimes n_j})$ and fidelities $F_i^{(j)}$ of the normalized outputs with the maximally entangled state of $\mathbb C^{d_i}\otimes\mathbb C^{d_i}$ such that
--   $$\frac1{n_j}\sum_ip_i^{(j)}\log_2 d_i^{(j)}\to D\quad(2.6),\qquad \frac1{n_j}\sum_ip_i^{(j)}(1-F_i^{(j)})\log_2 d_i^{(j)}\to0\quad(2.7).$$
--   * $D_\leftrightarrow(\sigma)$ is the supremum of such $D$, in `EReal`.
--
--   **Formalization Note** $p_i(1-F_i)$ is computed as $p_i-\langle\psi_{d_i}|T_i(\sigma^{\otimes n_j})|\psi_{d_i}\rangle$, which needs no division. Outcomes of an LOCC measurement are the leaves of the protocol tree; merging outcomes with the same output dimension would not change (2.6) or (2.7), which are linear in $p_i$ and $p_iF_i$. The book's "maximum number" is taken as the supremum. The published distillation rates on the platform are two-qubit (`BBPSSW.Distill`), one-way (`WolfBosonicCap`) or fixed-dimension deterministic (`FiniteLOCC`) and do not express the probabilistic, variable-dimension yield (2.6)–(2.7).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, §2.2.2, footnote 2, Eqs. (2.6)–(2.7), p. 22

import Mathlib

/-!
# LOCC-distillable entanglement `D↔` (footnote 2, Eqs. (2.6)–(2.7))

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §2.2.2, footnote 2,
p. 22 (PDF 32), with the class `C` of LOCC operations (§1, p. 14, PDF 24).

* `IsLOCCMeasurement ι d T`: a generalized measurement implemented by finitely many rounds of local
  operations and classical communication, with outcome set `ι`; outcome `i` leaves the parties with
  the unnormalized operator `T i (X)` on `H_i ⊗ H_i = ℂ^{d i} ⊗ ℂ^{d i}`. In each round one party
  applies a local generalized measurement (Kraus operators `E i j` from its current space to a new
  one, `∑_{i,j} E_{ij}† E_{ij} = 1`, outcome `i`), announces `i`, and the protocol continues with an
  outcome-dependent LOCC measurement.
* `nCopies σ n = σ^{⊗n}`, Alice holding all `n` copies of `H_A`, Bob all copies of `H_B`.
* `IsLOCCDistillable σ D`: there is a sequence `j = 1, 2, …` of LOCC measurements on `σ^{⊗ n_j}`,
  `n_j → ∞`, with outcome `i` of probability `p_i^{(j)} = tr[T_i(σ^{⊗ n_j})]` and fidelity
  `F_i^{(j)}` with the maximally entangled state of `H_i ⊗ H_i`, such that
  `(1/n_j) ∑_i p_i log₂ dim H_i → D` (2.6) and `(1/n_j) ∑_i p_i (1 − F_i) log₂ dim H_i → 0` (2.7).
* `distillableLOCC σ = D↔(σ)`, the supremum of such `D` in `EReal`.
-/

namespace EisertEntQIT.ModifiedREE

open Filter Topology

/-- Finite-round LOCC generalized measurements with outcome set `ι` and output `ℂ^{d i} ⊗ ℂ^{d i}`
for outcome `i` (unnormalized output `T i X`). -/
inductive IsLOCCMeasurement : {α β : Type} → [Fintype α] → [DecidableEq α] → [Fintype β] →
    [DecidableEq β] → (ι : Type) → [Fintype ι] → (d : ι → ℕ) →
    ((i : ι) → Matrix (α × β) (α × β) ℂ →
      Matrix (Fin (d i) × Fin (d i)) (Fin (d i) × Fin (d i)) ℂ) → Prop
  /-- Stop: both parties hold `ℂ^c`; a single outcome, the state is kept. -/
  | stop (c : ℕ) :
      IsLOCCMeasurement (α := Fin c) (β := Fin c) PUnit (fun _ => c)
        (fun _ (X : Matrix (Fin c × Fin c) (Fin c × Fin c) ℂ) => X)
  /-- Alice measures with Kraus operators `E i j : H_A → H_A'` (outcome `i`), announces `i`, and
  the protocol continues with `next i`. -/
  | alice {α β α' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype α']
      [DecidableEq α'] {k m : ℕ} (E : Fin k → Fin m → Matrix α' α ℂ)
      (complete : ∑ i, ∑ j, (E i j).conjTranspose * E i j = 1)
      (ι : Fin k → Type) [∀ i, Fintype (ι i)] (d : (i : Fin k) → ι i → ℕ)
      (next : (i : Fin k) → (l : ι i) → Matrix (α' × β) (α' × β) ℂ →
        Matrix (Fin (d i l) × Fin (d i l)) (Fin (d i l) × Fin (d i l)) ℂ)
      (valid : ∀ i, IsLOCCMeasurement (ι i) (d i) (next i)) :
      IsLOCCMeasurement (α := α) (β := β) (Σ i, ι i) (fun p => d p.1 p.2)
        (fun p (X : Matrix (α × β) (α × β) ℂ) => next p.1 p.2
          (∑ j, (Matrix.kroneckerMap (· * ·) (E p.1 j) (1 : Matrix β β ℂ) * X *
            (Matrix.kroneckerMap (· * ·) (E p.1 j) (1 : Matrix β β ℂ)).conjTranspose :
              Matrix (α' × β) (α' × β) ℂ)))
  /-- Bob measures with Kraus operators `E i j : H_B → H_B'` (outcome `i`), announces `i`, and the
  protocol continues with `next i`. -/
  | bob {α β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype β']
      [DecidableEq β'] {k m : ℕ} (E : Fin k → Fin m → Matrix β' β ℂ)
      (complete : ∑ i, ∑ j, (E i j).conjTranspose * E i j = 1)
      (ι : Fin k → Type) [∀ i, Fintype (ι i)] (d : (i : Fin k) → ι i → ℕ)
      (next : (i : Fin k) → (l : ι i) → Matrix (α × β') (α × β') ℂ →
        Matrix (Fin (d i l) × Fin (d i l)) (Fin (d i l) × Fin (d i l)) ℂ)
      (valid : ∀ i, IsLOCCMeasurement (ι i) (d i) (next i)) :
      IsLOCCMeasurement (α := α) (β := β) (Σ i, ι i) (fun p => d p.1 p.2)
        (fun p (X : Matrix (α × β) (α × β) ℂ) => next p.1 p.2
          (∑ j, (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (E p.1 j) * X *
            (Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (E p.1 j)).conjTranspose :
              Matrix (α × β') (α × β') ℂ)))

/-- `σ^{⊗n}` regrouped so that Alice holds the `n` copies of `H_A` and Bob the `n` copies of
`H_B`. -/
def nCopies {α β : Type} (σ : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ :=
  Matrix.of fun x y => ∏ k, σ (x.1 k, x.2 k) (y.1 k, y.2 k)

/-- `⟨ψ_d|Y|ψ_d⟩` for the maximally entangled state `|ψ_d⟩ = d^{-1/2} ∑_k |k⟩|k⟩` of
`ℂ^d ⊗ ℂ^d`. For the unnormalized output `Y = p ρ` of an outcome this is `p F`. -/
noncomputable def maxEntOverlap {d : ℕ} (Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  ((d : ℂ)⁻¹ * ∑ k, ∑ l, Y (k, k) (l, l)).re

/-- `D` is an LOCC-distillable rate of `σ` in the sense of footnote 2, Eqs. (2.6)–(2.7): there are
`n_j → ∞` and LOCC measurements `T^{(j)}` on `σ^{⊗ n_j}` with
`(1/n_j) ∑_i p_i^{(j)} log₂ dim H_i^{(j)} → D` and
`(1/n_j) ∑_i p_i^{(j)} (1 − F_i^{(j)}) log₂ dim H_i^{(j)} → 0`, where
`p_i^{(j)} = tr[T_i^{(j)}(σ^{⊗ n_j})]` and `p_i^{(j)} F_i^{(j)} = ⟨ψ|T_i^{(j)}(σ^{⊗ n_j})|ψ⟩`. -/
def IsLOCCDistillable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Matrix (α × β) (α × β) ℂ) (D : ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (ι : ℕ → Type) (_ : ∀ j, Fintype (ι j)) (d : (j : ℕ) → ι j → ℕ)
    (T : (j : ℕ) → (i : ι j) →
      Matrix ((Fin (n j) → α) × (Fin (n j) → β)) ((Fin (n j) → α) × (Fin (n j) → β)) ℂ →
        Matrix (Fin (d j i) × Fin (d j i)) (Fin (d j i) × Fin (d j i)) ℂ),
    (∀ j, IsLOCCMeasurement (ι j) (d j) (T j)) ∧
    Tendsto n atTop atTop ∧
    Tendsto (fun j => ((n j : ℝ))⁻¹ *
      ∑ i, (T j i (nCopies σ (n j))).trace.re * Real.logb 2 (d j i)) atTop (𝓝 D) ∧
    Tendsto (fun j => ((n j : ℝ))⁻¹ *
      ∑ i, ((T j i (nCopies σ (n j))).trace.re - maxEntOverlap (T j i (nCopies σ (n j)))) *
        Real.logb 2 (d j i)) atTop (𝓝 0)

/-- **LOCC-distillable entanglement** `D↔(σ)` (footnote 2, p. 22, PDF 32): the maximal `D` with
`IsLOCCDistillable σ D`, written as the supremum in `EReal`. -/
noncomputable def distillableLOCC {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (σ : Matrix (α × β) (α × β) ℂ) : EReal :=
  ⨆ (D : ℝ) (_ : IsLOCCDistillable σ D), (D : EReal)

end EisertEntQIT.ModifiedREE


