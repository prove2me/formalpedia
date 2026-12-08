-- Prove2me | Definitions.hex_c9.hex_f5.Def_EisertEntQIT_ClassicalInfo_Permuted
-- name    : EisertEntQIT_ClassicalInfo_Permuted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:38.822959+00:00
-- url     : https://prove2.me/theorems/c9f58aa6-123b-5e5e-8144-1bb68040d0b9
-- title:
--   Permutation operators, the permuted state $\sigma$ (5.40), the multiplicities $d_j$ (5.42), and the angular-momentum basis $|j,m,\alpha_j\rangle$ of $(\mathbb C^2)^{\otimes 2J}$
-- statement:
--   $(\mathbb C^2)^{\otimes n}$ has computational basis labels $x\in\{0,1\}^n$.
--
--   * The unitary of $\pi\in S_n$ (Eq. (5.38)): $\pi|\psi\rangle_1\otimes\cdots\otimes|\psi\rangle_n=|\psi\rangle_{\pi(1)}\otimes\cdots\otimes|\psi\rangle_{\pi(n)}$.
--   * **The permuted state** (Eqs. (5.40), (5.54), (5.70)): $\sigma=(n!)^{-2}\sum_{\pi_A,\pi_B\in S_n}(\pi_A\otimes\pi_B)\rho(\pi_A\otimes\pi_B)^\dagger$ on $(\mathbb C^2)^{\otimes n}\otimes(\mathbb C^2)^{\otimes n}$.
--   * $|\psi\rangle=(|00\rangle+|11\rangle)/\sqrt2$; the Schmidt form $\sqrt\alpha|00\rangle+\sqrt\beta|11\rangle$, $\beta=1-\alpha$ (5.72).
--   * $d_j=\frac{2j+1}{2J+1}\binom{2J+1}{J-j}$ (5.42), $p_j=(2j+1)/(2^{2J}d_j)$ (5.43), and $p_j(\alpha)=\sum_{m=-j}^j\alpha^{J-m}\beta^{J+m}/d_j$ (5.74).
--   * Collective spin on $(\mathbb C^2)^{\otimes n}$ with $|1\rangle$ spin up ($|j,m\rangle$ has $j-m$ qubits in $|0\rangle$, (5.9), (5.48)): $J_z=\sum_k\sigma_z^{(k)}/2$, $J_-=\sum_k|0\rangle\langle1|_k$, $J_+=\sum_k|1\rangle\langle0|_k$.
--   * An **angular-momentum basis** $|j,m,\alpha_j\rangle$ of $(\mathbb C^2)^{\otimes2J}$, $j=0,\dots,J$, $m=-j,\dots,j$, $\alpha_j=1,\dots,d_j$ (Eqs. (5.45)–(5.51)): an orthonormal family with $J_z|j,m,\alpha_j\rangle=m|j,m,\alpha_j\rangle$, $J_+|j,j,\alpha_j\rangle=0$ and $J_-|j,m,\alpha_j\rangle=\sqrt{(j+m)(j-m+1)}\,|j,m-1,\alpha_j\rangle$ for $m>-j$. For fixed $\alpha_j$ the vectors span a spin-$j$ irreducible representation of SU(2); $S_n$ acts on the label $\alpha_j$.
--   * $|\phi\rangle=\sum_{j,m,\alpha_j}|j,m,\alpha_j\rangle|j,m,\alpha_j\rangle/\sqrt{2^n}$ (5.53), $|\psi_j(\alpha_j,\beta_j)\rangle=\sum_m|j,m,\alpha_j\rangle|j,m,\beta_j\rangle/\sqrt{2j+1}$ (5.56), and the normalized $|\psi_j(\alpha_j,\beta_j)\rangle\propto\sum_m\alpha^{(j-m)/2}\beta^{(j+m)/2}|j,m,\alpha_j\rangle|j,m,\beta_j\rangle$ of (5.75) (square-root amplitudes; see Proposition 5.6).
--
--   **Formalization Note** Labels: $m=k-j$ with $k\in\{0,\dots,2j\}$; $\alpha_j\in\{1,\dots,d_j\}$ is stored $0$-based. $d_j$ is a natural number computed with exact division. The book builds its basis from Dicke states and singlets combined by permutations ((5.48)–(5.49)); that basis satisfies the angular-momentum relations above, and the definition admits every family that does. The normalization $(n!)^{-2}$ and the adjoint in $\sigma$ are absent from the printed (5.40); without them $\sigma$ has trace $(n!)^2$ (see Proposition 5.4).
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Eqs. (5.38)–(5.57), (5.72)–(5.75), pp. 93–99

import Mathlib
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic

/-!
# Loss of the order of `n` qubit pairs: permutation operators, the permuted state, the multiplicities
# `d_j`, and the angular-momentum (Schur–Weyl) basis `|j, m, α_j⟩` of `(ℂ²)^{⊗2J}`

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, §5.3, pp. 93–99
(PDF 103–109).

* `Qubits n = Fin n → Fin 2` indexes the computational basis of `(ℂ²)^{⊗n}`.
* `permOp π` is the unitary of `π ∈ S_n` (Eq. (5.38)): `π |ψ⟩_1 ⊗ … ⊗ |ψ⟩_n =
  |ψ⟩_{π(1)} ⊗ … ⊗ |ψ⟩_{π(n)}`, i.e. `(π v)(x) = v(x ∘ π⁻¹)`.
* `forgetOrder ρ` is the state after both parties lose the order of their `n` particles
  (Eqs. (5.40), (5.54), (5.70)): `σ = (n!)^{-2} ∑_{π_A, π_B ∈ S_n} (π_A ⊗ π_B) ρ (π_A ⊗ π_B)†`.
* `spinMultiplicity J j = d_j = (2j+1)/(2J+1) · binom(2J+1, J−j)` (Eqs. (5.42), (5.51)) and
  `weightMaxEnt J j = p_j = (2j+1)/(2^{2J} d_j)` (Eqs. (5.43), (5.57)).
* `IsSchurWeylBasis J e`: `e (j, m, α_j) = |j, m, α_j⟩`, `j = 0, …, J`, `m = −j, …, j` (stored as
  `k = m + j ∈ {0, …, 2j}`), `α_j = 1, …, d_j` (stored as `0, …, d_j − 1`), is an orthonormal family
  in `(ℂ²)^{⊗2J}` on which the collective spin acts in the standard way: `J_z |j,m,α⟩ = m |j,m,α⟩`,
  `J_+ |j,j,α⟩ = 0`, `J_- |j,m,α⟩ = √((j+m)(j−m+1)) |j,m−1,α⟩`. Here `|1⟩` is spin up: by
  Eqs. (5.9) and (5.48), `|j, m⟩` has `j − m` qubits in `|0⟩`, `|1,−1⟩ = |00⟩`, `|1,1⟩ = |11⟩`.
-/

namespace EisertEntQIT.ClassicalInfo

open Matrix

/-- The computational basis labels of `(ℂ²)^{⊗n}`. -/
abbrev Qubits (n : ℕ) := Fin n → Fin 2

/-- The unitary of a permutation `π ∈ S_n` on `(ℂ²)^{⊗n}` (Eq. (5.38)):
`π |ψ⟩_1 ⊗ … ⊗ |ψ⟩_n = |ψ⟩_{π(1)} ⊗ … ⊗ |ψ⟩_{π(n)}`, i.e. `(π v)(x) = v(x ∘ π⁻¹)`. -/
def permOp {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => if y = x ∘ ⇑π.symm then 1 else 0

/-- **The permuted state** (Eqs. (5.40), (5.54), (5.70)): both parties lose all classical
information about the order of their `n` particles,
`σ = (n!)^{-2} ∑_{π_A, π_B ∈ S_n} (π_A ⊗ π_B) ρ (π_A ⊗ π_B)†`. -/
noncomputable def forgetOrder {n : ℕ} (ρ : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) :
    Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ :=
  (((n.factorial : ℂ) ^ 2)⁻¹) • ∑ πA : Equiv.Perm (Fin n), ∑ πB : Equiv.Perm (Fin n),
    EisertEntQIT.ModifiedREE.prodOp (permOp πA) (permOp πB) * ρ * (EisertEntQIT.ModifiedREE.prodOp (permOp πA) (permOp πB))ᴴ

/-- The maximally entangled two-qubit vector `|ψ⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def bellVec : Fin 2 × Fin 2 → ℂ :=
  fun x => if x.1 = x.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- The multiplicity `d_j = (2j+1)/(2J+1) · binom(2J+1, J−j)` (Eqs. (5.42), (5.51)), the dimension of
the multiplicity space of spin `j` in `(ℂ²)^{⊗2J}`, `0 ≤ j ≤ J`. The division is exact. -/
def spinMultiplicity (J j : ℕ) : ℕ := (2 * j + 1) * Nat.choose (2 * J + 1) (J - j) / (2 * J + 1)

/-- `p_j = (2j+1)/(2^{2J} d_j)` (Eqs. (5.43), (5.57)). -/
noncomputable def weightMaxEnt (J j : ℕ) : ℝ :=
  (2 * j + 1 : ℝ) / ((2 : ℝ) ^ (2 * J) * (spinMultiplicity J j : ℝ))

/-- The number of qubits in `|1⟩` in the basis label `x`. -/
def numOnes {n : ℕ} (x : Qubits n) : ℕ := (Finset.univ.filter fun k => x k = 1).card

/-- Collective `J_z = ∑_k σ_z^{(k)}/2` with `|1⟩` spin up: `J_z |x⟩ = (#₁(x) − n/2) |x⟩`. -/
noncomputable def spinZ (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.diagonal fun x => (numOnes x : ℂ) - (n : ℂ) / 2

/-- Collective lowering operator `J_- = ∑_k |0⟩⟨1|_k`:
`(J_- v)(x) = ∑_{k : x_k = 0} v(x with x_k := 1)`. -/
def spinMinus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => ∑ k, if x k = 0 ∧ y = Function.update x k 1 then 1 else 0

/-- Collective raising operator `J_+ = ∑_k |1⟩⟨0|_k`:
`(J_+ v)(x) = ∑_{k : x_k = 1} v(x with x_k := 0)`. -/
def spinPlus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun x y => ∑ k, if x k = 1 ∧ y = Function.update x k 0 then 1 else 0

/-- Labels `(j, k, α)` of the basis `|j, m, α_j⟩` of `(ℂ²)^{⊗2J}`: `j ∈ {0, …, J}`,
`k = m + j ∈ {0, …, 2j}`, `α ∈ {0, …, d_j − 1}` (the book's `α_j = α + 1`). -/
abbrev SWIndex (J : ℕ) := Σ j : Fin (J + 1), Fin (2 * (j : ℕ) + 1) × Fin (spinMultiplicity J j)

/-- **Angular-momentum basis** `|j, m, α_j⟩` of `(ℂ²)^{⊗2J}` (Eqs. (5.45)–(5.50), p. 94, PDF 104):
`e ⟨j, (k, α)⟩ = |j, m = k − j, α + 1⟩` is orthonormal, and the collective spin acts on the label
`m` only: `J_z |j,m,α⟩ = m |j,m,α⟩`, `J_+ |j,j,α⟩ = 0` and
`J_- |j,m,α⟩ = √((j+m)(j−m+1)) |j,m−1,α⟩` for `m > −j`. The vectors with fixed `α_j` span a spin-`j`
irreducible representation of SU(2) (5.47); the label `α_j` runs over the multiplicity space on which
`S_n` acts (5.46). The basis of Eqs. (5.48)–(5.49) (Dicke states times singlets, combined by
permutations) is one such family. -/
structure IsSchurWeylBasis (J : ℕ) (e : SWIndex J → Qubits (2 * J) → ℂ) : Prop where
  orthonormal : ∀ s t : SWIndex J, ∑ x, star (e s x) * e t x = if s = t then 1 else 0
  spinZ_eq : ∀ s : SWIndex J,
    spinZ (2 * J) *ᵥ e s = (((s.2.1 : ℕ) : ℂ) - ((s.1 : ℕ) : ℂ)) • e s
  spinPlus_top : ∀ (j : Fin (J + 1)) (α : Fin (spinMultiplicity J j)),
    spinPlus (2 * J) *ᵥ e ⟨j, (Fin.last (2 * (j : ℕ)), α)⟩ = 0
  spinMinus_eq : ∀ (j : Fin (J + 1)) (k : Fin (2 * (j : ℕ) + 1)) (α : Fin (spinMultiplicity J j))
    (hk : 0 < (k : ℕ)),
    spinMinus (2 * J) *ᵥ e ⟨j, (k, α)⟩ =
      ((Real.sqrt ((k : ℝ) * (2 * (j : ℝ) - (k : ℝ) + 1)) : ℝ) : ℂ) •
        e ⟨j, (⟨(k : ℕ) - 1, by omega⟩, α)⟩

/-- `|φ⟩ = ∑_{j=0}^J ∑_{m=−j}^j ∑_{α_j=1}^{d_j} |j,m,α_j⟩|j,m,α_j⟩ / √(2^n)`, `n = 2J` (Eqs. (5.53),
(5.61), (5.62)), a vector of `H_A ⊗ H_B = (ℂ²)^{⊗2J} ⊗ (ℂ²)^{⊗2J}`. -/
noncomputable def phiSW {J : ℕ} (e : SWIndex J → Qubits (2 * J) → ℂ) :
    Qubits (2 * J) × Qubits (2 * J) → ℂ :=
  fun x => ((Real.sqrt ((2 : ℝ) ^ (2 * J)) : ℝ) : ℂ)⁻¹ * ∑ s, e s x.1 * e s x.2

/-- `|ψ_j(α_j, β_j)⟩ = ∑_{m=−j}^j |j,m,α_j⟩|j,m,β_j⟩ / √(2j+1)` (Eq. (5.56)). -/
noncomputable def psiSW {J : ℕ} (e : SWIndex J → Qubits (2 * J) → ℂ) (j : Fin (J + 1))
    (α β : Fin (spinMultiplicity J j)) : Qubits (2 * J) × Qubits (2 * J) → ℂ :=
  fun x => ((Real.sqrt (2 * (j : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
    ∑ k : Fin (2 * (j : ℕ) + 1), e ⟨j, (k, α)⟩ x.1 * e ⟨j, (k, β)⟩ x.2

/-- The two-qubit Schmidt form `√α|00⟩ + √β|11⟩`, `β = 1 − α` (Eq. (5.72)). -/
noncomputable def schmidtVec (α : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun x => if x.1 = x.2 then
    (if x.1 = 0 then ((Real.sqrt α : ℝ) : ℂ) else ((Real.sqrt (1 - α) : ℝ) : ℂ)) else 0

/-- `p_j = ∑_{m=−j}^j α^{J−m} β^{J+m} / d_j`, `β = 1 − α` (Eq. (5.74)); with `m = k − j`,
`J − m = J + j − k` and `J + m = J − j + k`. -/
noncomputable def weightSchmidt (J j : ℕ) (α : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (2 * j + 1), α ^ (J + j - k) * (1 - α) ^ (J - j + k)) /
    (spinMultiplicity J j : ℝ)

/-- The normalized vector `|ψ_j(α_j, β_j)⟩ ∝ ∑_{m=−j}^j α^{(j−m)/2} β^{(j+m)/2}
|j,m,α_j⟩|j,m,β_j⟩` of Eq. (5.75), with the square roots of the Schmidt weights (corrected: the
printed (5.75) has `α^{j−m} β^{j+m}`; see `proposition_5_6`), normalized by
`(∑_m α^{j−m} β^{j+m})^{1/2}`; `β = 1 − α`, `j − m = 2j − k`, `j + m = k`. -/
noncomputable def psiSchmidt {J : ℕ} (e : SWIndex J → Qubits (2 * J) → ℂ) (α : ℝ)
    (j : Fin (J + 1)) (a b : Fin (spinMultiplicity J j)) : Qubits (2 * J) × Qubits (2 * J) → ℂ :=
  fun x => ((Real.sqrt (∑ k ∈ Finset.range (2 * (j : ℕ) + 1),
      α ^ (2 * (j : ℕ) - k) * (1 - α) ^ k) : ℝ) : ℂ)⁻¹ *
    ∑ k : Fin (2 * (j : ℕ) + 1),
      ((Real.sqrt (α ^ (2 * (j : ℕ) - (k : ℕ)) * (1 - α) ^ (k : ℕ)) : ℝ) : ℂ) *
        e ⟨j, (k, a)⟩ x.1 * e ⟨j, (k, b)⟩ x.2

end EisertEntQIT.ClassicalInfo


