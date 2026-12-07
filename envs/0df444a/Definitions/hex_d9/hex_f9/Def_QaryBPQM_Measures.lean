-- Prove2me | Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
-- name    : QaryBPQM_Measures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:41.306156+00:00
-- url     : https://prove2.me/theorems/d9f92f5d-4db0-564f-a03e-de2f6227a972
-- title:
--   Channel fidelity, symmetric Holevo information and pretty-good-measurement error of a $q$-ary CQ channel
-- statement:
--   A **classical–quantum (CQ) channel** with input alphabet $[q]$ assigns to each input $u$ a density matrix $W(u)$ on a finite-dimensional space (Definition 1). For the uniform input distribution, Appendix C and Section II-E of the paper define:
--
--   1. the **root fidelity** $\operatorname{Tr}\sqrt{\sqrt\rho\,\sigma\sqrt\rho}$ of positive semidefinite $\rho,\sigma$;
--   2. the **channel fidelity**
--   $$F(W)=\frac1{q(q-1)}\sum_{u\ne u'}\operatorname{Tr}\sqrt{\sqrt{W(u)}\,W(u')\sqrt{W(u)}},$$
--   the sum running over ordered pairs of distinct inputs;
--   3. the **symmetric Holevo information**
--   $$I(W)=S\Big(\frac1q\sum_{u\in[q]}W(u)\Big)-\frac1q\sum_{u\in[q]}S(W(u)),\qquad S(\rho)=-\operatorname{Tr}\rho\log\rho ,$$
--   with the natural logarithm;
--   4. the **pretty good measurement** $M_j=\frac1q\,\bar\rho^{-1/2}\rho_j\,\bar\rho^{-1/2}$, where $\rho_j=W(j)$, $\bar\rho=\frac1q\sum_j\rho_j$ and the inverse is taken on the support of $\bar\rho$, and its **error probability** $P_{\mathrm{err}}(W)=1-\frac1q\sum_j\operatorname{Tr}(M_j\rho_j)$.
--
--   These functionals are defined for all CQ channels, including mixed outputs; the mission's lemmas compute them for symmetric PSCs and their combinations.
--
--   **Formalization Note** The von Neumann entropy is the published platform definition `FuchsThesis.Holevo.vnEntropy` (eigenvalues with multiplicity, natural logarithm). Square roots are Mathlib's `CFC.sqrt` (positive square root in the Loewner order) and the root fidelity stores the real part of the trace. $\bar\rho^{-1/2}$ on the support is the continuous functional calculus of $x\mapsto(\sqrt x)^{-1}$ with Lean's convention $0^{-1}=0$, which sends the zero eigenvalues to $0$.
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Definition 1 (PDF p. 1), Section II-D/E (PDF p. 2), Appendix C (PDF pp. 8–9)

import Mathlib
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy

/-!
# Information measures of q-ary CQ channels: channel fidelity, symmetric Holevo information,
# pretty-good-measurement error

Mandal, Pfister, arXiv:2601.21330v1, Section II-D/E (PDF p. 2) and Appendix C (PDF pp. 8–9).

A **CQ channel** with input alphabet `[q] = ℤ_q` (Definition 1, PDF p. 1) is encoded by its output
matrices `W : ZMod q → Matrix ι ι ℂ` on a finite-dimensional output space `ℂ^ι`. Every measure is
taken for the uniform input distribution. The functionals are the general ones of Appendix C,
valid for mixed outputs; logarithms are natural.
-/

noncomputable section

namespace QaryBPQM

open Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- The **root fidelity** `Tr √(√ρ σ √ρ)` of two positive semidefinite matrices, with `√·` the
positive semidefinite square root (Appendix C, PDF p. 9). The trace is real for PSD inputs; the
real part is stored. -/
def rootFid {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re

/-- The **channel fidelity** of a q-ary CQ channel with uniform input (Appendix C, PDF p. 9):
`F(W) = 1/(q(q−1)) Σ_{u ≠ u'} Tr √(√W(u) W(u') √W(u))`, the sum running over ordered pairs
`(u, u')` of distinct inputs. -/
def chanFid {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) : ℝ :=
  (1 / ((q : ℝ) * ((q : ℝ) - 1))) *
    ∑ u : ZMod q, ∑ u' ∈ (Finset.univ.erase u), rootFid (W u) (W u')

/-- The **symmetric Holevo information** of a q-ary CQ channel (Appendix C, PDF pp. 8–9):
`I(W) = S((1/q) Σ_u W(u)) − (1/q) Σ_u S(W(u))`, with `S(ρ) = −Tr ρ log ρ` the von Neumann entropy
in nats (`FuchsThesis.Holevo.vnEntropy`). -/
def holevo {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) : ℝ :=
  FuchsThesis.Holevo.vnEntropy ((1 / (q : ℂ)) • ∑ u : ZMod q, W u) -
    (1 / (q : ℝ)) * ∑ u : ZMod q, FuchsThesis.Holevo.vnEntropy (W u)

/-- The average output `ρ̄ = (1/q) Σ_j ρ_j` of a q-ary CQ channel (PDF p. 2, Section II-E). -/
def avgOut {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (W : ZMod q → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (1 / (q : ℂ)) • ∑ j : ZMod q, W j

/-- `ρ̄^{−1/2}` with the inverse taken on the support of `ρ̄`: the functional calculus of
`x ↦ (√x)⁻¹` with `0 ↦ 0` (Lean's `0⁻¹ = 0`) applied to the Hermitian matrix `ρ̄` (PDF p. 2). -/
def invSqrtOnSupport {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) ρ

/-- The **pretty good measurement** (square-root measurement) operators
`M_j = (1/q) ρ̄^{−1/2} ρ_j ρ̄^{−1/2}`, `ρ̄ = (1/q) Σ_j ρ_j`, the inverse taken on the support of `ρ̄`
(Section II-E, PDF p. 2). -/
def pgmOp {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (j : ZMod q) : Matrix ι ι ℂ :=
  (1 / (q : ℂ)) • (invSqrtOnSupport (avgOut W) * W j * invSqrtOnSupport (avgOut W))

/-- The **error probability of the pretty good measurement** for the uniform ensemble of outputs,
`P_err(W) = 1 − (1/q) Σ_j Tr(M_j ρ_j)` (Section II-E, PDF p. 2; Appendix D, PDF p. 12). -/
def pgmErr {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) : ℝ :=
  1 - (1 / (q : ℝ)) * ∑ j : ZMod q, (pgmOp W j * W j).trace.re

end QaryBPQM


