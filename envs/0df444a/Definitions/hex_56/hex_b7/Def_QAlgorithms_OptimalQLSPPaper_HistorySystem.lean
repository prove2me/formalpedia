-- Prove2me | Definitions.hex_56.hex_b7.Def_QAlgorithms_OptimalQLSPPaper_HistorySystem
-- name    : QAlgorithms_OptimalQLSPPaper_HistorySystem
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-10T22:46:16.341657+00:00
-- url     : https://prove2.me/theorems/56b76fd4-3831-571c-8349-756f4a92020a
-- title:
--   Clock-based circuit-to-matrix construction (§3.1)
-- statement:
--   The cyclic $3L$-step clock unitary $U$ (compute with $G_1,\dots,G_L$, idle, uncompute with $G_L^\dagger,\dots,G_1^\dagger$), $A=\tfrac12(\mathbb 1-\alpha U)$ with $\alpha=1-2/\kappa$, the right-hand side $|1\rangle|\psi_0\rangle$, the idle clock values $\{L+1,\dots,2L\}$ and the circuit output $G_L\cdots G_1|\psi_0\rangle$. The clock is 0-based in Lean.
--
--   Source: Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
noncomputable section

open scoped Matrix ComplexConjugate

namespace QAlgorithms.OptimalQLSPPaper

/-- arXiv:2609.35660v1, §3.1: the operator applied on the clock step leaving time `t`
(0-based clock `t ∈ {0, …, 3L−1}`, the paper's `t+1`): `G_{t+1}` while computing (`t < L`),
`𝟙` while idling (`L ≤ t < 2L`), and `G_{3L−t}†` while uncomputing (`2L ≤ t`). -/
def stageGate {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Fin L → Matrix ι ι ℂ)
    (t : Fin (3 * L)) : Matrix ι ι ℂ :=
  if h : t.val < L then G ⟨t.val, h⟩
  else if h2 : t.val < 2 * L then 1
  else (G ⟨3 * L - 1 - t.val, by have := t.isLt; omega⟩)ᴴ

/-- arXiv:2609.35660v1, §3.1, Lemma 11: the cyclic clock unitary
`U = Σ_ℓ |ℓ+1⟩⟨ℓ| ⊗ G_ℓ + Σ_ℓ |L+ℓ+1⟩⟨L+ℓ| ⊗ 𝟙 + Σ_ℓ |2L+ℓ+1⟩⟨2L+ℓ| ⊗ G_{L−ℓ+1}†`
with `|3L+1⟩ ≡ |1⟩` (0-based clock; `finRotate` is `t ↦ t+1 mod 3L`). -/
def historyU {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Fin L → Matrix ι ι ℂ) :
    Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ :=
  Matrix.of fun p q => if p.1 = finRotate (3 * L) q.1 then stageGate G q.1 p.2 q.2 else 0

/-- arXiv:2609.35660v1, §3.1: `A = ½(𝟙 − αU)` with `α = 1 − 2/κ`. -/
def historyA {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Fin L → Matrix ι ι ℂ)
    (kappa : ℝ) : Matrix (Fin (3 * L) × ι) (Fin (3 * L) × ι) ℂ :=
  (1 / 2 : ℂ) • (1 - (((1 - 2 / kappa : ℝ)) : ℂ) • historyU G)

/-- arXiv:2609.35660v1, §3.1: the right-hand side `|b⟩ = |1⟩|ψ₀⟩` (clock value `0`, 0-based). -/
def historyB {L : ℕ} {ι : Type*} (hL : 0 < L) (psi0 : ι → ℂ) : Fin (3 * L) × ι → ℂ :=
  fun p => if p.1 = ⟨0, by omega⟩ then psi0 p.2 else 0

/-- arXiv:2609.35660v1, §3.1: the idle ("middle") clock values `{L+1, …, 2L}`, 0-based `[L, 2L)`. -/
def IsMiddleClock {L : ℕ} (t : Fin (3 * L)) : Prop := L ≤ t.val ∧ t.val < 2 * L

/-- arXiv:2609.35660v1, §3.1: `|ψ_out⟩ = G_L ⋯ G_1 |ψ₀⟩` (`G 0` is applied first). -/
def circuitApply {L : ℕ} {ι : Type*} [Fintype ι] (G : Fin L → Matrix ι ι ℂ) (psi0 : ι → ℂ) :
    ι → ℂ :=
  (List.ofFn G).foldl (fun v g => g *ᵥ v) psi0

end QAlgorithms.OptimalQLSPPaper


