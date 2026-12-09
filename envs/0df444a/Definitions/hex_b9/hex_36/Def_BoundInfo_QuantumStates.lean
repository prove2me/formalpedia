-- Prove2me | Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates
-- name    : BoundInfo_QuantumStates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:42.853477+00:00
-- url     : https://prove2.me/theorems/b936ad9b-b53b-5645-9f72-49c70f25c22d
-- title:
--   The Horodecki qutrit states $\sigma_\alpha$, the canonical purification $|\Psi_\alpha\rangle$ and the $\alpha$-adapted measurements
-- statement:
--   Qutrits are indexed by $\mathbb F_3$; $|\Phi\rangle=(|00\rangle+|11\rangle+|22\rangle)/\sqrt3$; $\beta=5-\alpha$.
--
--   - $\sigma_\alpha=\frac27|\Phi\rangle\langle\Phi|+\frac\alpha{21}\sum_{(i,j)\in\{(0,1),(1,2),(2,0)\}}|ij\rangle\langle ij|+\frac{5-\alpha}{21}\sum_{(i,j)\in\{(1,0),(2,1),(0,2)\}}|ij\rangle\langle ij|$ (J.1).
--   - $|\Psi_\alpha\rangle=\sqrt{\tfrac27}|\Phi\rangle|\perp\rangle_E+\sqrt{\tfrac\alpha{21}}\sum_i|i,i{+}1\rangle|i,i{+}1\rangle_E+\sqrt{\tfrac{5-\alpha}{21}}\sum_i|i{+}1,i\rangle|i{+}1,i\rangle_E$ (I.48), with seven orthonormal flags ordered $k=\Phi,01,12,20,10,21,02$.
--   - $A_0=\mathrm{diag}(0,\frac12,1)$, $B_0=\mathrm{diag}(1,\frac12,0)$, $A_1=1-A_0$, $B_1=1-B_0$ (J.2); $E_z=\sum_kq_\alpha(z\mid k)|k\rangle\langle k|$, $z\in\{0,1,\perp\}$ (J.3), with $q_\alpha(0\mid\cdot)=(0,0,0,\frac1{10\alpha},\frac1\beta,\frac1\beta,0)$, $q_\alpha(1\mid\cdot)=(0,\frac1\alpha,\frac1\alpha,0,0,0,\frac1{10\beta})$, $q_\alpha(\perp\mid\cdot)=1-q_\alpha(0\mid\cdot)-q_\alpha(1\mid\cdot)$ (J.4, read from the page image).
--   - The outcome law $P(x,y,z)=\langle\Psi_\alpha|A_x\otimes B_y\otimes E_z|\Psi_\alpha\rangle$ (p. 22), and the refinement vectors $|\eta_{z,\ell}\rangle=\sum_{k\in S_z}\sqrt{q_\alpha(z\mid k)/r_z}\,\omega_z^{\ell n_z(k)}|k\rangle$ (J.5) for an enumeration $n_z$ of $S_z=\{k:q_\alpha(z\mid k)>0\}$, $\omega_z=e^{2\pi i/r_z}$.
--
--   **Formalization Note** Eve's outcomes are `Option (Fin 2)` (`none` $=\perp$). $P(x,y,z)$ is the real part of the inner product (it is real). The enumeration is any bijection $S_z\simeq$ `Fin r`.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (I.48), p. 20; Eqs. (J.1)-(J.5), p. 21; p. 22

import Mathlib

set_option autoImplicit false

open Classical Matrix Kronecker

noncomputable section

/-!
The Horodecki qutrit states, their canonical purification and the α-adapted measurements
(Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (I.48), p. 20; Eqs. (J.1)-(J.5), p. 21).

Alice's and Bob's qutrits are indexed by `ZMod 3`; the two-qutrit space by `ZMod 3 × ZMod 3`
(`|ij⟩` is the basis vector `(i, j)`). Eve's seven orthonormal flags are indexed by `Fin 7` in
the order `k = Φ, 01, 12, 20, 10, 21, 02` of p. 21 (index `0` is `Φ`). Eve's three outcomes
`z ∈ {0, 1, ⊥}` are `Option (Fin 2)` with `none = ⊥`. Throughout, `β = 5 − α`.
-/

namespace BoundInfo

/-- The ordered pair `(i, j)` labelling the flag `k` (`k = 1, …, 6` ↦ `01, 12, 20, 10, 21, 02`;
the entry for `k = 0 = Φ` is unused). -/
def flagPair (k : Fin 7) : ZMod 3 × ZMod 3 :=
  ![(0, 0), (0, 1), (1, 2), (2, 0), (1, 0), (2, 1), (0, 2)] k

/-- `|Φ⟩ = (|00⟩ + |11⟩ + |22⟩)/√3`. -/
def phiVec : ZMod 3 × ZMod 3 → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 3)⁻¹ : ℝ) else 0

/-- The Horodecki state (J.1):
`σ_α = (2/7)|Φ⟩⟨Φ| + (α/21) ∑_{(i,j) ∈ {(0,1),(1,2),(2,0)}} |ij⟩⟨ij|
  + ((5−α)/21) ∑_{(i,j) ∈ {(1,0),(2,1),(0,2)}} |ij⟩⟨ij|`.
The pairs `(i, j)` with `j − i = 1` are the first set and those with `j − i = 2` the second. -/
def horodeckiState (α : ℝ) : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ :=
  ((2 / 7 : ℝ) : ℂ) • vecMulVec phiVec (star phiVec) +
    Matrix.diagonal (fun p : ZMod 3 × ZMod 3 =>
      if p.2 - p.1 = 1 then ((α / 21 : ℝ) : ℂ)
      else if p.2 - p.1 = 2 then (((5 - α) / 21 : ℝ) : ℂ) else 0)

/-- The canonical purification (I.48):
`|Ψ_α⟩ = √(2/7)|Φ⟩|⊥⟩_E + √(α/21) ∑ᵢ |i,i+1⟩|i,i+1⟩_E + √((5−α)/21) ∑ᵢ |i+1,i⟩|i+1,i⟩_E`,
a vector of `ℂ^{(ZMod 3 × ZMod 3) × Fin 7}` with Eve's flag as the last index. -/
def purification (α : ℝ) : (ZMod 3 × ZMod 3) × Fin 7 → ℂ :=
  fun v =>
    if v.2 = 0 then ((Real.sqrt (2 / 7) : ℝ) : ℂ) * phiVec v.1
    else if v.1 = flagPair v.2 then
      (if (v.2 : ℕ) ≤ 3 then ((Real.sqrt (α / 21) : ℝ) : ℂ)
        else ((Real.sqrt ((5 - α) / 21) : ℝ) : ℂ))
    else 0

/-- Alice's binary POVM (J.2): `A₀ = diag(0, 1/2, 1)`, `A₁ = 1 − A₀`. -/
def aliceEffect (x : Fin 2) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.diagonal (fun i : ZMod 3 =>
    let a0 : ℂ := if i = 0 then 0 else if i = 1 then 1 / 2 else 1
    if x = 0 then a0 else 1 - a0)

/-- Bob's binary POVM (J.2): `B₀ = diag(1, 1/2, 0)`, `B₁ = 1 − B₀`. -/
def bobEffect (y : Fin 2) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.diagonal (fun i : ZMod 3 =>
    let b0 : ℂ := if i = 0 then 1 else if i = 1 then 1 / 2 else 0
    if y = 0 then b0 else 1 - b0)

/-- The conditional probabilities `q_α(z | k)` of (J.4) (flags `k = Φ, 01, 12, 20, 10, 21, 02`):
`q_α(0|·) = (0, 0, 0, 1/(10α), 1/β, 1/β, 0)`, `q_α(1|·) = (0, 1/α, 1/α, 0, 0, 0, 1/(10β))`,
`q_α(⊥|·) = 1 − q_α(0|·) − q_α(1|·)`. -/
def adaptedProb (α : ℝ) (z : Option (Fin 2)) (k : Fin 7) : ℝ :=
  let β := 5 - α
  let q0 : Fin 7 → ℝ := ![0, 0, 0, 1 / (10 * α), 1 / β, 1 / β, 0]
  let q1 : Fin 7 → ℝ := ![0, 1 / α, 1 / α, 0, 0, 0, 1 / (10 * β)]
  match z with
    | some l => if l = 0 then q0 k else q1 k
    | none => 1 - q0 k - q1 k

/-- Eve's α-adapted effect (J.3), `E_z = ∑ₖ q_α(z | k) |k⟩⟨k|`. -/
def eveEffect (α : ℝ) (z : Option (Fin 2)) : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.diagonal (fun k => ((adaptedProb α z k : ℝ) : ℂ))

/-- The outcome law of the α-adapted measurements on `|Ψ_α⟩` (p. 22):
`P(x, y, z) = Tr[(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩⟨Ψ_α|] = ⟨Ψ_α|A_x ⊗ B_y ⊗ E_z|Ψ_α⟩` (real part). -/
def adaptedLaw (α : ℝ) : Fin 2 × Fin 2 × Option (Fin 2) → ℝ :=
  fun p => (star (purification α) ⬝ᵥ
    (((aliceEffect p.1 ⊗ₖ bobEffect p.2.1) ⊗ₖ eveEffect α p.2.2) *ᵥ purification α)).re

/-- The rank-one refinement vectors (J.5): for an enumeration `n_z : S_z ≃ Fin r` of
`S_z = {k : q_α(z | k) > 0}` and `ω_z = e^{2πi/r}`,
`|η_{z,ℓ}⟩ = ∑_{k ∈ S_z} √(q_α(z | k)/r) ω_z^{ℓ n_z(k)} |k⟩`. -/
def refinementVec (α : ℝ) (z : Option (Fin 2)) {r : ℕ}
    (nz : {k : Fin 7 // 0 < adaptedProb α z k} ≃ Fin r) (ℓ : ℕ) : Fin 7 → ℂ :=
  fun k =>
    if h : 0 < adaptedProb α z k then
      ((Real.sqrt (adaptedProb α z k / r) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I / r) ^ (ℓ * ((nz ⟨k, h⟩ : Fin r) : ℕ))
    else 0

end BoundInfo


