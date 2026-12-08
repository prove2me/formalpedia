-- Prove2me | Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced
-- name    : InfoPotentialQIC_Reduced
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:14.201551+00:00
-- url     : https://prove2.me/theorems/3f8ef33d-5ae0-5b3f-946a-67769d195238
-- title:
--   The $4\times4$ family $\hat\rho_{TQ}(s,\omega,z)$, $\sigma_{TQ}$, $\tilde\rho_{TQ}(\omega,z)$, $d_\omega(z)$, $\varphi_u$ and $\kappa_u$
-- statement:
--   With $a=\sqrt{(1-z^2)/3}$, $s\in[0,1]$, $|\omega|\le1$ (Section 6.2),
--   $$\hat\rho_{TQ}(s,\omega,z)=|0\rangle\langle0|_T\otimes a^2\begin{pmatrix}1&s\\s&1\end{pmatrix}+|1\rangle\langle1|_T\otimes\begin{pmatrix}a^2&az\omega\\az\bar\omega&z^2\end{pmatrix},$$
--   $\hat\rho_Q=\operatorname{Tr}_T\hat\rho_{TQ}$ and $\sigma_{TQ}(s,\omega,z)=\alpha_T\otimes\hat\rho_Q(s,\omega,z)$ with $\alpha_T=\operatorname{diag}(2/3,1/3)$. With $t=|\omega|^2$, $h=1-(1-t)z^2$ (Lemma A.4),
--   $$\tilde\rho_{TQ}(\omega,z)=\frac1h\Big[|0\rangle\langle0|_T\otimes a^2\begin{pmatrix}1&1\\1&1\end{pmatrix}+|1\rangle\langle1|_T\otimes\begin{pmatrix}a^2&az\omega\\az\bar\omega&tz^2\end{pmatrix}\Big],\qquad d_\omega(z)=\det\operatorname{Tr}_T\tilde\rho_{TQ}(\omega,z).$$
--   $\varphi_u(d)=\frac{(u+1)(u+2)}u\cdot\frac d{1+u+u^2d}$ (Lemma A.3) and $\kappa_u=\ell\,\varphi_u'(d_0)$ with $\ell=2/(3\sqrt3)$, $d_0=1/9$ (Lemma A.5).
--
--   **Formalization Note** $T$ and $Q$ are qubits indexed by `Bool` ($|0\rangle=$ `false`). The conjugate $\bar\omega$ sits in the lower-left entry of the second block (page image, p. 21; the text layer drops the overline). $d_\omega(z)$ is the real part of the (real) determinant.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Section 6.2, p. 21; Lemmas A.3–A.5, pp. 29–30

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

/-!
# The `4 × 4` family `ρ̂_TQ(s, ω, z)`, `σ_TQ`, the pure-block state `ρ̃_TQ(ω, z)`, `d_ω(z)`, `φ_u`
and `κ_u`

Yao and Zhou, arXiv:2609.39328v2, Section 6.2 (p. 21), Lemma A.3 (p. 29), Lemma A.4 (p. 29) and
Lemma A.5 (p. 30). Both `T` and `Q` are qubits, indexed by `Bool` (`|0⟩ = false`); the index of
`T ⊗ Q` is `(t, q)`. Throughout `a = √((1 − z²)/3)`.
-/

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

noncomputable section

namespace InfoPotentialQIC

/-- `a = √((1 − z²)/3)`. -/
def aOf (z : ℝ) : ℝ := Real.sqrt ((1 - z ^ 2) / 3)

/-- `ρ̂_TQ(s, ω, z) = |0⟩⟨0|_T ⊗ a² [[1, s], [s, 1]] + |1⟩⟨1|_T ⊗ [[a², a z ω], [a z ω̄, z²]]`. -/
def rhoHat (s : ℝ) (ω : ℂ) (z : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun tq tq' =>
    if tq.1 ≠ tq'.1 then 0
    else if tq.1 = false then
      ((aOf z : ℂ) ^ 2) * (if tq.2 = tq'.2 then 1 else (s : ℂ))
    else
      match tq.2, tq'.2 with
      | false, false => (aOf z : ℂ) ^ 2
      | false, true => (aOf z : ℂ) * (z : ℂ) * ω
      | true, false => (aOf z : ℂ) * (z : ℂ) * conj ω
      | true, true => (z : ℂ) ^ 2

/-- `ρ̂_Q(s, ω, z) = Tr_T ρ̂_TQ(s, ω, z)`. -/
def rhoHatQ (s : ℝ) (ω : ℂ) (z : ℝ) : Matrix Bool Bool ℂ := ptraceL (rhoHat s ω z)

/-- `σ_TQ(s, ω, z) = α_T ⊗ ρ̂_Q(s, ω, z)` with `α_T = diag(2/3, 1/3)`. -/
def sigmaTQ (s : ℝ) (ω : ℂ) (z : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  alphaAND ⊗ₖ rhoHatQ s ω z

/-- Lemma A.4: with `t = |ω|²` and `h = 1 − (1 − t) z²`,
`ρ̃_TQ(ω, z) = (1/h) [ |0⟩⟨0|_T ⊗ a² [[1, 1], [1, 1]] + |1⟩⟨1|_T ⊗ [[a², a z ω], [a z ω̄, t z²]] ]`. -/
def rhoTilde (ω : ℂ) (z : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  let t : ℝ := Complex.normSq ω
  let h : ℝ := 1 - (1 - t) * z ^ 2
  fun tq tq' =>
    ((1 / h : ℝ) : ℂ) *
      (if tq.1 ≠ tq'.1 then 0
      else if tq.1 = false then (aOf z : ℂ) ^ 2
      else
        match tq.2, tq'.2 with
        | false, false => (aOf z : ℂ) ^ 2
        | false, true => (aOf z : ℂ) * (z : ℂ) * ω
        | true, false => (aOf z : ℂ) * (z : ℂ) * conj ω
        | true, true => (t : ℂ) * (z : ℂ) ^ 2)

/-- `d_ω(z) = det ρ̃_Q` with `ρ̃_Q = Tr_T ρ̃_TQ(ω, z)` (Lemma A.4; the determinant is real). -/
def dOmega (ω : ℂ) (z : ℝ) : ℝ := (Matrix.det (ptraceL (rhoTilde ω z))).re

/-- `φ_u(d) = ((u + 1)(u + 2)/u) · d / (1 + u + u² d)` (Lemma A.3). -/
def phiU (u d : ℝ) : ℝ := (u + 1) * (u + 2) / u * d / (1 + u + u ^ 2 * d)

/-- `κ_u = ℓ φ′_u(d₀)` with `ℓ = 2/(3√3)` and `d₀ = 1/9` (Section 6.2, Lemma A.5). -/
def kappaU (u : ℝ) : ℝ := 2 / (3 * Real.sqrt 3) * deriv (phiU u) (1 / 9)

end InfoPotentialQIC


