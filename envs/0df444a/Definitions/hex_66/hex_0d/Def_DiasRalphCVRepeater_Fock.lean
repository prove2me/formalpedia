-- Prove2me | Definitions.hex_66.hex_0d.Def_DiasRalphCVRepeater_Fock
-- name    : DiasRalphCVRepeater_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:57.023256+00:00
-- url     : https://prove2.me/theorems/660d63e9-d986-5388-ab1e-1cabecb0ebcf
-- title:
--   Single-mode Fock space: number and coherent states, displacement $D(\gamma)$, quadrature moments of $\hat X=a+a^\dagger$
-- statement:
--   A single-mode vector is given by its coefficients $v_n=\langle n|v\rangle$ in the number basis of $\ell^2(\mathbb N,\mathbb C)$; there is no photon-number cutoff.
--
--   - $|n\rangle$ is the number state; the coherent state is $|z\rangle=\sum_n e^{-|z|^2/2}\frac{z^n}{\sqrt{n!}}|n\rangle$ (published coefficients).
--   - The displacement $D(\gamma)=\exp(\gamma a^\dagger-\bar\gamma a)$ acts by $(D(\gamma)v)_m=\sum_n\langle m|D(\gamma)|n\rangle v_n$, with the published normal-ordered matrix $\langle m|D(\gamma)|n\rangle=e^{-|\gamma|^2/2}\sum_{j\le\min(m,n)}\frac{\sqrt{m!\,n!}}{j!(m-j)!(n-j)!}\gamma^{m-j}(-\bar\gamma)^{n-j}$. In particular $D(\gamma)|0\rangle=|\gamma\rangle$.
--   - $\langle v|v\rangle=\sum_n|v_n|^2$.
--   - The quadrature is $\hat X=a+a^\dagger$, so the vacuum has variance $1$: $(\hat Xv)_n=\sqrt n\,v_{n-1}+\sqrt{n+1}\,v_{n+1}$, $\langle v|\hat X|v\rangle=\operatorname{Re}\sum_n\bar v_n(\hat Xv)_n$ and $\langle v|\hat X^2|v\rangle=\|\hat Xv\|^2=\sum_n|(\hat Xv)_n|^2$.
--
--   **Formalization Note** The series are `tsum`s; every theorem that uses them states their convergence as a conclusion. The term $\sqrt n\,v_{n-1}$ at $n=0$ reads $v_0$ under natural-number subtraction but is multiplied by $\sqrt0=0$.
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Appendix A, pp. 6-7 (eqs. (9), (13), (17), (25), (28))

import Mathlib
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39

/-!
# Single-mode Fock space: number states, coherent states, displacement, quadrature moments

Dias, Ralph, *Quantum Repeaters Using Continuous Variable Teleportation*, arXiv:1611.02794v1,
Appendix A, pp. 6-7 (eqs. (9), (13), (17), (25), (28)).

A single-mode vector is given by its coefficients `v : ℕ → ℂ` in the number basis `|n⟩`
(`v n = ⟨n|v⟩`); the Hilbert space is `ℓ²(ℕ, ℂ)`, no photon-number cutoff.

* `numState n = |n⟩`.
* Coherent state `|z⟩ = ∑ₙ e^{-|z|²/2} zⁿ/√(n!) |n⟩`: the published
  `Dependency50.P39.coherentCoefficient`.
* Displacement `D(γ) = exp(γ a† − γ̄ a)` acting on coefficient vectors through the published
  normal-ordered Fock matrix `⟨m|D(γ)|n⟩ = Dependency50.P39.displacementMatrix γ m n`.
* `normSq v = ⟨v|v⟩ = ∑ₙ |vₙ|²`.
* Quadrature `X = a + a†` (vacuum variance `1`): `(Xv)ₙ = √n v_{n-1} + √(n+1) v_{n+1}`,
  `⟨v|X|v⟩ = Re ∑ₙ v̄ₙ (Xv)ₙ`, `⟨v|X²|v⟩ = ‖Xv‖² = ∑ₙ |(Xv)ₙ|²`.
-/

noncomputable section

open scoped ComplexConjugate

namespace DiasRalphCVRepeater

/-- The number state `|n⟩` as a coefficient vector. -/
def numState (n : ℕ) : ℕ → ℂ := fun m => if m = n then 1 else 0

/-- The coherent state `|z⟩`, `⟨n|z⟩ = e^{-|z|²/2} zⁿ/√(n!)` (published coefficients). -/
def coherent (z : ℂ) : ℕ → ℂ :=
  QAlgorithms.Papers.Independent.Dependency50.P39.coherentCoefficient z

/-- The displacement operator `D(γ) = exp(γ a† − γ̄ a)` applied to a coefficient vector:
`(D(γ) v)ₘ = ∑ₙ ⟨m|D(γ)|n⟩ vₙ`. -/
def displace (γ : ℂ) (v : ℕ → ℂ) : ℕ → ℂ :=
  fun m => ∑' n, QAlgorithms.Papers.Independent.Dependency50.P39.displacementMatrix γ m n * v n

/-- The squared norm `⟨v|v⟩ = ∑ₙ |vₙ|²`. -/
def normSq (v : ℕ → ℂ) : ℝ := ∑' n, ‖v n‖ ^ 2

/-- The quadrature `X = a + a†` applied to a coefficient vector:
`(Xv)ₙ = √n v_{n-1} + √(n+1) v_{n+1}` (the first term vanishes at `n = 0`). -/
def xApply (v : ℕ → ℂ) : ℕ → ℂ :=
  fun n => (Real.sqrt n : ℂ) * v (n - 1) + (Real.sqrt (n + 1) : ℂ) * v (n + 1)

/-- The (unnormalised) first moment `⟨v|X|v⟩ = Re ∑ₙ v̄ₙ (Xv)ₙ`. -/
def xMean (v : ℕ → ℂ) : ℝ := (∑' n, conj (v n) * xApply v n).re

/-- The (unnormalised) second moment `⟨v|X²|v⟩ = ‖Xv‖² = ∑ₙ |(Xv)ₙ|²`. -/
def x2Mean (v : ℕ → ℂ) : ℝ := ∑' n, ‖xApply v n‖ ^ 2

end DiasRalphCVRepeater


