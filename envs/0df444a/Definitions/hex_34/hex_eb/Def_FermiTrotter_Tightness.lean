-- Prove2me | Definitions.hex_34.hex_eb.Def_FermiTrotter_Tightness
-- name    : FermiTrotter_Tightness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:35:24.040553+00:00
-- url     : https://prove2.me/theorems/34ebda41-1e77-5407-b792-1b04955f9ffc
-- title:
--   The tightness examples: $T,V$ of (139), $\widetilde T,\widetilde V$ of (141), the states (142) and (149)
-- statement:
--   * (139): $T=\sum_{j,k=0}^{n-1}A_j^\dagger A_k$, $V=\sum_{x,y=0}^{n/2-1}N_xN_y$, i.e. $\tau$ is the all-ones matrix and $\nu$ the all-ones block on the top-left $n/2\times n/2$ corner.
--   * (141): $\widetilde T=nN_0$ and $\widetilde V=\frac1{n^2}\sum_{j,k,l,m}\big(\sum_{x=0}^{n/2-1}e^{2\pi ix(k-j)/n}\big)\big(\sum_{y=0}^{n/2-1}e^{2\pi iy(m-l)/n}\big)A_j^\dagger A_kA_l^\dagger A_m$.
--   * (142): $|\widetilde\psi_\eta\rangle=(|010\cdots0\,1\cdots1\rangle+|100\cdots0\,1\cdots1\rangle)/\sqrt2$ and $|\widetilde\phi_\eta\rangle=(|010\cdots0\,1\cdots1\rangle+i|100\cdots0\,1\cdots1\rangle)/\sqrt2$, with $\eta-1$ trailing ones.
--   * (149): let $|a\rangle$ have modes $1,\dots,\eta-1$ and $n/2$ occupied, and $|b\rangle$ modes $0,\dots,\eta-1$ occupied. Then $|\psi_\eta\rangle=(|a\rangle+i|b\rangle)/\sqrt2$ and $|\phi_\eta\rangle=(|a\rangle+|b\rangle)/\sqrt2$.
--
--   **Formalization Note** Modes are 0-based as in the paper. $n/2$ is natural-number division; the statements take $n=2m$ even, as Section 5 assumes.
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, p. 33–35 (Eqs. (139), (141), (142), (149))

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder

noncomputable section

namespace FermiTrotter

/-!
# The tightness examples

Su, Huang, Campbell, *Nearly tight Trotterization of interacting electrons*, arXiv:2012.09194v2,
Section 5 (p. 33–35): Eqs. (139), (141), (142), (149).

* (139): `T = Σ_{j,k=0}^{n−1} A†_jA_k`, `V = Σ_{x,y=0}^{n/2−1} N_xN_y`, i.e. `τ` the all-ones matrix
  and `ν` the all-ones block on the top-left `n/2 × n/2` corner (`n` even).
* (141): `T̃ = n N_0` and
  `Ṽ = (1/n²) Σ_{j,k,l,m} (Σ_{x=0}^{n/2−1} e^{2πix(k−j)/n}) (Σ_{y=0}^{n/2−1} e^{2πiy(m−l)/n}) A†_jA_kA†_lA_m`.
* (142): `|ψ̃_η⟩ = (|010⋯0 1⋯1⟩ + |100⋯0 1⋯1⟩)/√2`, `|φ̃_η⟩ = (|010⋯0 1⋯1⟩ + i|100⋯0 1⋯1⟩)/√2`,
  with `η − 1` trailing ones (modes `n−η+1, …, n−1`).
* (149): with `|a⟩ = |0 1⋯1 0⋯0⟩|1 0⋯0⟩` (first block of `n/2` modes: mode `0` empty, modes
  `1, …, η−1` occupied; second block: mode `n/2` occupied) and `|b⟩ = |1 1⋯1 0⋯0⟩|0⋯0⟩` (modes
  `0, …, η−1` occupied), `|ψ_η⟩ = (|a⟩ + i|b⟩)/√2` and `|φ_η⟩ = (|a⟩ + |b⟩)/√2`.

**Formalization Note.** Modes are 0-based as in the paper. `n/2` is natural-number division; the
statements using these objects take `n = 2m` even, as Section 5 assumes (p. 33, p. 35).
`T̃` is written as `Σ_j [j = 0] n N_j`, which is `n N_0` for `n ≥ 1`.
-/

variable {n : ℕ}

/-- The all-ones coefficient matrix `τ` of (139) (`‖τ‖ = n`). -/
def tauOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ => 1

/-- The coefficient matrix `ν` of (139): all-ones on the top-left `n/2 × n/2` block, `0` elsewhere
(`‖ν‖_max = 1`). -/
def nuBlock (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun x y => if x.val < n / 2 ∧ y.val < n / 2 then 1 else 0

/-- `T̃ = n N_0` (Eq. (141)). -/
def fourierT (n : ℕ) : Op n := ∑ j : Fin n, if j.val = 0 then (n : ℂ) • num j else 0

/-- The phase sum `Σ_{x=0}^{n/2−1} e^{2πi x a / n}` of Eq. (141). -/
def phaseSum (n : ℕ) (a : ℂ) : ℂ :=
  ∑ x ∈ Finset.range (n / 2), Complex.exp (2 * Real.pi * Complex.I * x * a / n)

/-- `Ṽ = (1/n²) Σ_{j,k,l,m} (Σ_x e^{2πix(k−j)/n})(Σ_y e^{2πiy(m−l)/n}) A†_jA_kA†_lA_m`
(Eq. (141)). -/
def fourierV (n : ℕ) : Op n :=
  ((1 : ℂ) / (n : ℂ) ^ 2) •
    ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      (phaseSum n ((k.val : ℂ) - j.val) * phaseSum n ((m.val : ℂ) - l.val)) •
        (cre j * ann k * cre l * ann m)

/-- The configuration `|010⋯0 1⋯1⟩` of (142): modes `1` and `n−η+1, …, n−1` occupied. -/
def confTildeA (n η : ℕ) : RealTsirelson.Fock n :=
  fun i => if i.val = 1 ∨ n - η + 1 ≤ i.val then 1 else 0

/-- The configuration `|100⋯0 1⋯1⟩` of (142): modes `0` and `n−η+1, …, n−1` occupied. -/
def confTildeB (n η : ℕ) : RealTsirelson.Fock n :=
  fun i => if i.val = 0 ∨ n - η + 1 ≤ i.val then 1 else 0

/-- `|ψ̃_η⟩ = (|010⋯0 1⋯1⟩ + |100⋯0 1⋯1⟩)/√2` (Eq. (142)). -/
def psiTilde (n η : ℕ) : Vec n :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (confTildeA n η) + basisVec (confTildeB n η))

/-- `|φ̃_η⟩ = (|010⋯0 1⋯1⟩ + i|100⋯0 1⋯1⟩)/√2` (Eq. (142)). -/
def phiTilde (n η : ℕ) : Vec n :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (confTildeA n η) + Complex.I • basisVec (confTildeB n η))

/-- The configuration `|0 1⋯1 0⋯0⟩|1 0⋯0⟩` of (149): modes `1, …, η−1` and `n/2` occupied. -/
def confA (n η : ℕ) : RealTsirelson.Fock n :=
  fun i => if (1 ≤ i.val ∧ i.val < η) ∨ i.val = n / 2 then 1 else 0

/-- The configuration `|1 1⋯1 0⋯0⟩|0⋯0⟩` of (149): modes `0, …, η−1` occupied. -/
def confB (n η : ℕ) : RealTsirelson.Fock n :=
  fun i => if i.val < η then 1 else 0

/-- `|ψ_η⟩ = (|0 1⋯1 0⋯0⟩|1 0⋯0⟩ + i|1 1⋯1 0⋯0⟩|0⋯0⟩)/√2` (Eq. (149)). -/
def psiEta (n η : ℕ) : Vec n :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (confA n η) + Complex.I • basisVec (confB n η))

/-- `|φ_η⟩ = (|0 1⋯1 0⋯0⟩|1 0⋯0⟩ + |1 1⋯1 0⋯0⟩|0⋯0⟩)/√2` (Eq. (149)). -/
def phiEta (n η : ℕ) : Vec n :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (basisVec (confA n η) + basisVec (confB n η))

end FermiTrotter


