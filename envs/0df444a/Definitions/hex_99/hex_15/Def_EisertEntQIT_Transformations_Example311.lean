-- Prove2me | Definitions.hex_99.hex_15.Def_EisertEntQIT_Transformations_Example311
-- name    : EisertEntQIT_Transformations_Example311
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:31.180585+00:00
-- url     : https://prove2.me/theorems/9915f8ab-2309-5843-88a6-e61028ff773a
-- title:
--   The states σ, ρ, |ψ⟩, |φ⟩, |ϕ⟩, χ of Example 3.11 and the catalyst ω of Eq. (3.62)
-- statement:
--   On $\mathcal H=\mathbb C^5\otimes\mathbb C^5$ (basis $|1\rangle,\dots,|5\rangle$ indexed $0,\dots,4$), with `schmidtVec c` $=\sum_ic_i|ii\rangle$:
--
--   * $|\psi\rangle=\sqrt{0.38}|11\rangle+\sqrt{0.38}|22\rangle+\sqrt{0.095}|33\rangle+\sqrt{0.095}|44\rangle+\sqrt{0.05}|55\rangle$ (Eq. (3.56));
--   * $|\varphi\rangle=\sqrt{0.5}|11\rangle+\sqrt{0.25}|22\rangle+\sqrt{0.25}|33\rangle$ (Eq. (3.57));
--   * $|\phi\rangle=\sqrt{0.4}|11\rangle+\sqrt{0.4}|22\rangle+\sqrt{0.1}|33\rangle+\sqrt{0.1}|44\rangle$ (Eq. (3.58));
--   * $\sigma(\lambda)=\lambda|\psi\rangle\langle\psi|+(1-\lambda)|55\rangle\langle55|$ and $\rho(\lambda)=\mu|\varphi\rangle\langle\varphi|+(1-\mu)|55\rangle\langle55|$, $\mu=0.95\lambda$ (Eqs. (3.54)-(3.55));
--   * $\chi=\Pi|\psi\rangle\langle\psi|\Pi$, $\Pi=1-|55\rangle\langle55|$ (Lemma 3.3 with $\eta=\xi=|5\rangle$);
--   * the catalyst vector $\sqrt{0.4}|66\rangle+\sqrt{0.6}|77\rangle$ of Eq. (3.62) on a separate system $\mathcal K=\mathbb C^2\otimes\mathbb C^2$ ($|6\rangle\mapsto0$, $|7\rangle\mapsto1$).
--
--   **Formalization Note** The book writes the catalyst basis as $|6\rangle,|7\rangle$; these label a second bipartite system, not further vectors of $\mathbb C^5$. Decimal coefficients are exact reals.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 3.11, pp. 66-67 (PDF 76-77), Eqs. (3.54)-(3.58), (3.62)

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

/-!
# The states of Example 3.11 and the catalyst of Eq. (3.62)

J. Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Example 3.11,
pp. 66-67 (PDF 76-77), Eqs. (3.54)-(3.58), (3.62).

The book's basis `|1⟩, …, |5⟩` of `H_A = H_B = ℂ⁵` is `Fin 5` with `|i⟩ ↦ i − 1`; the catalyst's
basis `|6⟩, |7⟩` (Eq. (3.62)) is that of a separate system `K_A = K_B = ℂ²`, `|6⟩ ↦ 0`, `|7⟩ ↦ 1`.
-/

namespace EisertEntQIT.Transformations

open scoped ComplexConjugate

/-- The vector `Σ_i c_i |ii⟩ ∈ ℂⁿ ⊗ ℂⁿ` in Schmidt form with real coefficients `c_i`. -/
noncomputable def schmidtVec {n : ℕ} (c : Fin n → ℝ) : EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then (c p.1 : ℂ) else 0

/-- Eq. (3.56): `|ψ⟩ = √0.38|11⟩ + √0.38|22⟩ + √0.095|33⟩ + √0.095|44⟩ + √0.05|55⟩`. -/
noncomputable def ex311Psi : EuclideanSpace ℂ (Fin 5 × Fin 5) :=
  schmidtVec ![Real.sqrt 0.38, Real.sqrt 0.38, Real.sqrt 0.095, Real.sqrt 0.095, Real.sqrt 0.05]

/-- Eq. (3.57): `|φ⟩ = √0.5|11⟩ + √0.25|22⟩ + √0.25|33⟩`. -/
noncomputable def ex311Phi : EuclideanSpace ℂ (Fin 5 × Fin 5) :=
  schmidtVec ![Real.sqrt 0.5, Real.sqrt 0.25, Real.sqrt 0.25, 0, 0]

/-- Eq. (3.58): `|ϕ⟩ = √0.4|11⟩ + √0.4|22⟩ + √0.1|33⟩ + √0.1|44⟩`. -/
noncomputable def ex311Varphi : EuclideanSpace ℂ (Fin 5 × Fin 5) :=
  schmidtVec ![Real.sqrt 0.4, Real.sqrt 0.4, Real.sqrt 0.1, Real.sqrt 0.1, 0]

/-- The product vector `|55⟩`. -/
noncomputable def ex311Five : EuclideanSpace ℂ (Fin 5 × Fin 5) :=
  schmidtVec ![0, 0, 0, 0, 1]

/-- Eq. (3.54): `σ = λ|ψ⟩⟨ψ| + (1 − λ)|55⟩⟨55|`. -/
noncomputable def ex311Sigma (t : ℝ) : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  (t : ℂ) • QAlgorithms.pureDensity ex311Psi + ((1 - t : ℝ) : ℂ) • QAlgorithms.pureDensity ex311Five

/-- Eq. (3.55): `ρ = μ|φ⟩⟨φ| + (1 − μ)|55⟩⟨55|` with `μ = 0.95 λ`. -/
noncomputable def ex311Rho (t : ℝ) : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  ((0.95 * t : ℝ) : ℂ) • QAlgorithms.pureDensity ex311Phi +
    ((1 - 0.95 * t : ℝ) : ℂ) • QAlgorithms.pureDensity ex311Five

/-- `χ = Π|ψ⟩⟨ψ|Π` with `Π = 1 − |55⟩⟨55|`, Eq. (3.15) for Example 3.11 (`η = ξ = |5⟩`). -/
noncomputable def ex311Chi : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ :=
  (1 - QAlgorithms.pureDensity ex311Five) * QAlgorithms.pureDensity ex311Psi *
    (1 - QAlgorithms.pureDensity ex311Five)

/-- Eq. (3.62): the catalyst vector `√0.4|66⟩ + √0.6|77⟩` of `K = ℂ² ⊗ ℂ²`. -/
noncomputable def ex311Omega : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  schmidtVec ![Real.sqrt 0.4, Real.sqrt 0.6]

end EisertEntQIT.Transformations


