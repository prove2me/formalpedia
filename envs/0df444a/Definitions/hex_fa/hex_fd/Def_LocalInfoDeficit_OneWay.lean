-- Prove2me | Definitions.hex_fa.hex_fd.Def_LocalInfoDeficit_OneWay
-- name    : LocalInfoDeficit_OneWay
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:31.35142+00:00
-- url     : https://prove2.me/theorems/fafda9d5-b76d-5f45-b3d8-b50240840cdb
-- title:
--   One-way quantum deficit $\Delta^\to$, one-way classical deficit $\Delta^\to_{cl}$ and the Henderson-Vedral measure $C_{HV}$
-- statement:
--   Let $\rho$ be a bipartite state on $\mathbb C^\alpha\otimes\mathbb C^\beta$, with Alice's whole space $\mathbb C^\alpha$. For an orthonormal basis $(|i\rangle)$ of $\mathbb C^\alpha$, set $p_i=\operatorname{tr}(\rho\,|i\rangle\langle i|\otimes1)$ and $\rho^i_B=\operatorname{tr}_A\big((|i\rangle\langle i|\otimes1)\rho(|i\rangle\langle i|\otimes1)\big)/p_i$ (eq. (80)). Define:
--
--   - $\Delta^\to(\rho)=\inf\big[H(p)+\sum_ip_iS(\rho^i_B)\big]-S(\rho)$ (eq. (81));
--   - $\Delta^\to_{cl}(\rho)=\sup\big[(S(\rho_A)-H(p))+(S(\rho_B)-\sum_ip_iS(\rho^i_B))\big]$ (eq. (86));
--   - $C_{HV}(\rho)=\sup\big[S(\rho_B)-\sum_ip_iS(\rho^i_B)\big]$ (eq. (87)).
--
--   Each extremum runs over the orthonormal bases of $\mathbb C^\alpha$. $C_{HV}$ is taken over projective measurements on Alice's space, enlarged where needed, as the paper takes it (p. 29).
--
--   Two constructions are also defined. $\rho^{\otimes n}$ of a bipartite $\rho$ is the state on $(\mathbb C^\alpha)^{\otimes n}\otimes(\mathbb C^\beta)^{\otimes n}$ in which Alice holds her $n$ systems jointly. $\rho\otimes|0^k\rangle\langle0^k|_A$ adds $k$ pure qubits to Alice's side.
--
--   **Formalization Note** Terms with $p_i=0$ are dropped (the paper's $\rho^i_B$ is undefined there). The extrema are real `⨅`/`⨆` over the unitary group, a nonempty index set. For a state the bracket of (81) is $\ge0$ and those of (86)-(87) are bounded above, so no junk value occurs.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section XII A, eqs. (80)-(81), p. 27; Section XIV A, eqs. (86)-(87), p. 29

import Mathlib
import Definitions.hex_a6.hex_b9.Def_LocalInfoDeficit_BasisEntropy

open Matrix

namespace LocalInfoDeficit

/-!
# One-way deficits and the Henderson-Vedral measure

arXiv:quant-ph/0410090v1, Section XII A, eqs. (80)-(81) (p. 27); Section XIV A, eqs. (86)-(87)
(p. 29).

A bipartite state is a matrix on `α × β` (Alice's whole space `ℂ^α`, Bob's `ℂ^β`). Alice dephases
her whole space in an orthonormal basis `(|i⟩)` (the columns of a unitary `W`) and sends it to Bob:

* `condB W ρ i = tr_A((|i⟩⟨i| ⊗ 1) ρ (|i⟩⟨i| ⊗ 1))`, the unnormalized conditional state of Bob;
  `probA W ρ i = p_i = tr(ρ (|i⟩⟨i| ⊗ 1))` (eq. (80)); `ρ^i_B = condB/p_i`.
* `condEnt W ρ = Σ_{p_i > 0} p_i S(ρ^i_B)` (terms with `p_i = 0` dropped).
* `oneWay ρ = ∆→(ρ) = inf_{bases} [H(p) + Σ_i p_i S(ρ^i_B)] − S(ρ)` (eq. (81), with
  `S(ρ′_A) = H(p)`).
* `oneWayClassical ρ = ∆cl→(ρ) = sup_{bases} [(S(ρ_A) − H(p)) + (S(ρ_B) − Σ_i p_i S(ρ^i_B))]`
  (eq. (86)).
* `chv ρ = C_HV(ρ) = sup_{bases} (S(ρ_B) − Σ_i p_i S(ρ^i_B))` (eq. (87)), over projective rank-one
  measurements of Alice's (possibly enlarged) space, as the paper takes it (p. 29).

**Formalization Note** The infimum/supremum are Mathlib's real `⨅`/`⨆` over the unitary group of
`ℂ^α`, which is nonempty. For a density matrix the bracket of (81) is the entropy of a state, hence
`≥ 0`, and the brackets of (86)-(87) are at most `S(ρ_A) + S(ρ_B)` and `S(ρ_B)`; so the extrema
are genuine and no junk value occurs.
-/

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Alice's reduced state `ρ_A = tr_B ρ`. -/
def margA (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  Matrix.of fun a a' => ∑ b, ρ (a, b) (a', b)

/-- Bob's reduced state `ρ_B = tr_A ρ`. -/
def margB (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  Matrix.of fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Bob's unnormalized conditional state `tr_A((|i⟩⟨i| ⊗ 1) ρ (|i⟩⟨i| ⊗ 1))`, `|i⟩` the `i`-th
column of `W`. -/
def condB (W : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) (i : α) : Matrix β β ℂ :=
  Matrix.of fun b b' => ∑ a, ∑ a', star (W a i) * ρ (a, b) (a', b') * W a' i

/-- `p_i = tr(ρ (|i⟩⟨i| ⊗ 1))` (eq. (80)). -/
noncomputable def probA (W : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) (i : α) : ℝ :=
  (condB W ρ i).trace.re

/-- `Σ_{p_i > 0} p_i S(ρ^i_B)`, `ρ^i_B = condB W ρ i / p_i`. -/
noncomputable def condEnt (W : Matrix α α ℂ) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ∑ i, if probA W ρ i = 0 then 0
    else probA W ρ i * QAlgorithms.vnEntropy (((probA W ρ i)⁻¹ : ℂ) • condB W ρ i)

/-- The one-way (Alice to Bob) quantum deficit `∆→` (eq. (81)). -/
noncomputable def oneWay (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  (⨅ W : Matrix.unitaryGroup α ℂ, (shannon2 (probA (W : Matrix α α ℂ) ρ) +
    condEnt (W : Matrix α α ℂ) ρ)) - QAlgorithms.vnEntropy ρ

/-- The one-way classical deficit `∆cl→` (eq. (86)). -/
noncomputable def oneWayClassical (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ⨆ W : Matrix.unitaryGroup α ℂ,
    ((QAlgorithms.vnEntropy (margA ρ) - shannon2 (probA (W : Matrix α α ℂ) ρ)) +
      (QAlgorithms.vnEntropy (margB ρ) - condEnt (W : Matrix α α ℂ) ρ))

/-- The Henderson-Vedral classical correlation `C_HV` over Alice's rank-one projective
measurements (eq. (87)). -/
noncomputable def chv (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ⨆ W : Matrix.unitaryGroup α ℂ,
    (QAlgorithms.vnEntropy (margB ρ) - condEnt (W : Matrix α α ℂ) ρ)

/-- `n` copies of a bipartite state with Alice holding her `n` systems jointly:
`(ρ^{⊗n})_{(a,b),(a',b')} = Π_i ρ_{(a_i,b_i),(a'_i,b'_i)}`. -/
def bipTpow (ρ : Matrix (α × β) (α × β) ℂ) (n : ℕ) :
    Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ :=
  Matrix.of fun x y => ∏ i : Fin n, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- `ρ ⊗ |0^k⟩⟨0^k|_A`: `k` pure qubits added to Alice's side. -/
def ancAlice (ρ : Matrix (α × β) (α × β) ℂ) (k : ℕ) :
    Matrix ((α × (Fin k → Fin 2)) × β) ((α × (Fin k → Fin 2)) × β) ℂ :=
  Matrix.of fun x y => if x.1.2 = 0 ∧ y.1.2 = 0 then ρ (x.1.1, x.2) (y.1.1, y.2) else 0

end LocalInfoDeficit


