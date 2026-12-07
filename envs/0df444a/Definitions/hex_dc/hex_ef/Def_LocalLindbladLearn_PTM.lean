-- Prove2me | Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
-- name    : LocalLindbladLearn_PTM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:15.588456+00:00
-- url     : https://prove2.me/theorems/dcefa98a-c1b6-5905-a60e-5b3455298c20
-- title:
--   Dissipative site degree $\mathfrak d_{\mathrm{dis}}$ and PTM entries $R_{vw}(t)$, $L_{vw}$
-- statement:
--   Let $\mathcal L$ be the Lindbladian with Hamiltonian coefficients $h_a\in\mathbb R$ and dissipative coefficients $\gamma_{bc}\in\mathbb C$ (the published `ArbLindbladLearn.Coeffs`, generator `ArbLindbladLearn.gen`),
--   $$\mathcal L(\rho)=\sum_{a\neq0}-ih_a[P_a,\rho]+\sum_{b,c\neq0}\gamma_{bc}\Big(P_b\rho P_c-\tfrac12\{P_cP_b,\rho\}\Big)$$
--   (Definition 2.8, p. 14). This module defines:
--
--   1. the dissipative site degree (Definition 2.10, p. 14)
--   $$\mathfrak d_{\mathrm{dis}}=\max_{i\in[n]}\big|\{(b,c)\in\Gamma_k:\gamma_{bc}\neq0,\ i\in\mathrm{supp}(b,c)\}\big|,$$
--   counting ordered pairs as printed;
--   2. the normalized Pauli matrix element $2^{-n}\operatorname{tr}(P_v\Phi(P_w))$ of a superoperator $\Phi$;
--   3. the Pauli transfer matrix entries (Definition 2.12, Eqs. (5)–(6), p. 15)
--   $$R_{vw}(t)=2^{-n}\operatorname{tr}\big(P_v e^{t\mathcal L}(P_w)\big),\qquad L_{vw}=\frac{d}{dt}R_{vw}(t)\Big|_{t=0}=2^{-n}\operatorname{tr}\big(P_v\mathcal L(P_w)\big).$$
--
--   The entries $L_{vw}$, $(v,w)\in\mathcal T_k$, are what Algorithm 1 estimates; $R_{vw}(t)$ is what each shadow experiment measures.
--
--   **Formalization Note** $R_{vw}$ and $L_{vw}$ are the real parts of the traces; for a Lindbladian these traces are real ($e^{t\mathcal L}$ and $\mathcal L$ map Hermitian operators to Hermitian operators), so nothing is discarded. The semigroup $e^{t\mathcal L}$ is the published matrix exponential `evolution`. The maximum over qubits is a `Finset.sup` in $\mathbb N$ (equal to $0$ when $n=0$; every statement assumes $n\ge1$).
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Definition 2.10, p. 14 (PDF 16); Definition 2.12, Eqs. (5)–(7), p. 15 (PDF 17)

import Mathlib
import Definitions.hex_c8.hex_cc.Def_LocalLindbladLearn_PauliLabels
import Definitions.hex_f4.hex_8e.Def_ArbLindbladLearn_gen

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# Dissipative site degree and the Pauli transfer matrix of a Lindbladian

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Definition 2.10 (p. 14, PDF 16) and Definition 2.12, Eqs. (5)–(6)
(p. 15, PDF 17).

A Lindbladian is given by its coefficients `c : ArbLindbladLearn.Coeffs n` (Hamiltonian
coefficients `h_a ∈ ℝ`, dissipative coefficients `γ_bc ∈ ℂ`); its generator is the published
`ArbLindbladLearn.gen c`,
`ℒ(ρ) = Σ_{a≠0} −i h_a [P_a, ρ] + Σ_{b,c≠0} γ_bc (P_b ρ P_c − ½{P_c P_b, ρ})` (Definition 2.8), and
`e^{tℒ}` is the published `evolution (gen c) t`.
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing ArbLindbladLearn

/-- The dissipative site degree (Definition 2.10, p. 14)
`𝔡_dis = max_{i ∈ [n]} |{(b, c) ∈ Γ_k : γ_bc ≠ 0, i ∈ supp(b, c)}|`, counting ordered pairs as
printed.

**Formalization Note** The maximum over qubits is a `Finset.sup` in `ℕ` (the value is `0` when
`n = 0`; every statement using it assumes `n ≥ 1`). -/
def ddis {n : ℕ} (k : ℕ) (c : Coeffs n) : ℕ := by
  classical
  exact Finset.univ.sup (fun i : Fin n =>
    ((Gammak n k).filter (fun p => c.γ p.1 p.2 ≠ 0 ∧ i ∈ pairSupport p.1 p.2)).card)

/-- The normalized Pauli matrix element `2^{−n} tr(P_v Φ(P_w))` of a superoperator `Φ` on `n`
qubits. For `Φ = e^{tℒ}` it is the PTM entry `R_vw(t)` (Eq. (5)); for `Φ = ℒ` it is the PTM
generator entry `L_vw` (Eq. (6)). -/
def ptmC {n : ℕ} (Φ : Super (Qubits n) (Qubits n)) (v w : Pauli n) : ℂ :=
  (pauliMatrix v * applySuper Φ (pauliMatrix w)).trace / (2 ^ n : ℂ)

/-- The PTM entry `R_vw(t) = 2^{−n} tr(P_v e^{tℒ}(P_w))` of the Lindbladian with coefficients `c`
(Definition 2.12, Eq. (5), p. 15).

**Formalization Note** The real part is taken: `e^{tℒ}` maps the Hermitian `P_w` to a Hermitian
operator, so the trace is real and nothing is discarded. The function is defined for every real
`t`; the paper uses `t ≥ 0`. -/
def ptmR {n : ℕ} (c : Coeffs n) (t : ℝ) (v w : Pauli n) : ℝ :=
  (ptmC (evolution (gen c) t) v w).re

/-- The PTM generator entry `L_vw = R'_vw(0) = 2^{−n} tr(P_v ℒ(P_w))` (Definition 2.12, Eq. (6),
p. 15).

**Formalization Note** Real part, as for `ptmR`: `ℒ` maps Hermitian operators to Hermitian
operators. -/
def ptmL {n : ℕ} (c : Coeffs n) (v w : Pauli n) : ℝ :=
  (ptmC (gen c) v w).re

end LocalLindbladLearn


