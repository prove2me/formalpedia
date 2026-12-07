-- Prove2me | Definitions.hex_fa.hex_78.Def_BulkSpectralGap_Construction
-- name    : BulkSpectralGap_Construction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:56.587606+00:00
-- url     : https://prove2.me/theorems/fa783af3-dd90-5a46-ad73-9ad34c550e98
-- title:
--   The undecidability construction $F=\{\tilde H_I\}$ of Section 3.1 and the XY system of Section 3.2
-- statement:
--   The chain built in Section 3.1 from a pair $h^{(1)}\in M_r(\mathbb C)$, $h^{(2)}\in M_{r^2}(\mathbb C)$.
--
--   1. **Single-site space** (Eq. (S58)): $\tilde{\mathcal H}=\mathbb C|A\rangle\oplus\big((\mathbb C^r\oplus\mathbb C|\perp\rangle)\otimes\mathbb C^2\big)$, of dimension $2r+3$, with projections $P_A=|A\rangle\langle A|$ and $P_B=1-P_A$.
--   2. **Embeddings** (Eq. (S59)): $\iota_r(x)=0\oplus\big((x\oplus0)\otimes 1_2\big)$ and $\iota_2(y)=0\oplus(1_{r+1}\otimes y)$.
--   3. **XY projection** (Eq. (S60)): $q=|11\rangle\langle11|+\tfrac12(|01\rangle-|10\rangle)(\langle01|-\langle10|)$.
--   4. **Interaction** (Eq. (S61)):
--   $$\tilde h^{(1)}=\iota_r(h^{(1)}),\qquad \tilde h^{(2)}=(\iota_r\otimes\iota_r)(h^{(2)})+(\iota_2\otimes\iota_2)(q)+2\,(P_A\otimes P_B+P_B\otimes P_A),$$
--   and $\tilde H_I=\sum_{i\in I}\tilde h^{(1)}_i+\sum_{\{i,i+1\}\subseteq I}\tilde h^{(2)}_{i,i+1}$ (Eq. (S62)).
--   5. **Open-boundary Hamiltonians of the input** (Eq. (S56)): $K_N=\sum_{i=1}^N h^{(1)}_i+\sum_{i=1}^{N-1}h^{(2)}_{i,i+1}$ on $\{1,\dots,N\}$.
--   6. **States and projections**: $\omega_A=\bigotimes|A\rangle$ (Eq. (S65)) and $P^A_i$, the projection $P_A$ at site $i$.
--   7. **XY system** (Section 3.2): the qubit chain with nearest-neighbour term $q$, and $\nu=\bigotimes|0\rangle$ (Eq. (S66)).
--
--   With $h^{(1)}(m),h^{(2)}(m)$ from [Bau+20, Theorem 22, Lemma 23] this is the family $F(m)$ of Theorem 3.1.
--
--   **Formalization Note** The basis of $\tilde{\mathcal H}$ is `Option (Option (Fin r) × Fin 2)`: `none` is $|A\rangle$, `some (some k, b)` is $e_k\otimes|b\rangle$, `some (none, b)` is $|\perp\rangle\otimes|b\rangle$. $K_N\ge1$ is stated as $K_N-1\succeq0$ and $\lambda_0(K_N)<-4$ as $K_N+4\not\succeq0$.
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Section 3.1-3.2, Eqs. (S56), (S58)-(S66), pp. 26-27

import Mathlib
import Definitions.hex_ff.hex_47.Def_BulkSpectralGap_Lattices

open Matrix
open scoped ComplexOrder

noncomputable section

namespace BulkSpectralGap

/-!
# The construction of Section 3.1 and the XY system of Section 3.2

arXiv:2606.03836v5, Eqs. (S56) and (S58)–(S66), pp. 26–27.

**Formalization Note.**
* The single-site space `𝓗̃ = ℂ|A⟩ ⊕ ((ℂ^r ⊕ ℂ|⊥⟩) ⊗ ℂ²)` (Eq. (S58)) has the basis `Site r =
  Option (Option (Fin r) × Fin 2)`: `none` is `|A⟩`, `some (some k, b)` is `e_k ⊗ |b⟩`, and
  `some (none, b)` is `|⊥⟩ ⊗ |b⟩` (dimension `2r + 3`).
* `iotaR x = 0 ⊕ ((x ⊕ 0) ⊗ 1₂)` and `iota2 y = 0 ⊕ (1_{r+1} ⊗ y)` (Eq. (S59)); `projA = |A⟩⟨A|`,
  `projB = 1 − projA`.
* `qXY = |11⟩⟨11| + ½(|01⟩ − |10⟩)(⟨01| − ⟨10|)` on `ℂ² ⊗ ℂ²` (Eq. (S60)), basis `|b₁ b₂⟩ = (b₁, b₂)`.
* `hTilde₁ = ι_r(h⁽¹⁾)`, `hTilde₂ = (ι_r ⊗ ι_r)(h⁽²⁾) + (ι₂ ⊗ ι₂)(q) + 2(P_A ⊗ P_B + P_B ⊗ P_A)`
  (Eq. (S61)); `constrDyn h⁽¹⁾ h⁽²⁾` is the chain with these terms (Eq. (S62)).
* `K_N = ∑_{i=1}^N h⁽¹⁾_i + ∑_{i=1}^{N−1} h⁽²⁾_{i,i+1}` on `{1,…,N}` (Eq. (S56)), as an element of
  `A_{{1,…,N}}`; `K_N ≥ 1` is `K_N − 1 ⪰ 0` and `λ₀(K_N) < −4` is `¬ (K_N + 4 ⪰ 0)`.
* `omegaA` is the product state `⊗|A⟩` (Eq. (S65)); `xyDyn` the qubit chain with the
  nearest-neighbour term `q` (Section 3.2) and `nu` the product state `⊗|0⟩` (Eq. (S66)).
-/

/-- Basis of the single-site space `𝓗̃` of Eq. (S58). -/
abbrev Site (r : ℕ) := Option (Option (Fin r) × Fin 2)

variable {r : ℕ}

/-- `ι_r(x) = 0 ⊕ ((x ⊕ 0) ⊗ 1₂)` (Eq. (S59)). -/
def iotaR (x : Matrix (Fin r) (Fin r) ℂ) : Matrix (Site r) (Site r) ℂ
  | some (some k, b), some (some k', b') => if b = b' then x k k' else 0
  | _, _ => 0

/-- `ι₂(y) = 0 ⊕ (1_{r+1} ⊗ y)` (Eq. (S59)). -/
def iota2 (y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Site r) (Site r) ℂ
  | some (o, b), some (o', b') => if o = o' then y b b' else 0
  | _, _ => 0

/-- `(ι_r ⊗ ι_r)(h)` for `h ∈ M_{r²}(ℂ)`. -/
def iotaR2 (h : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) :
    Matrix (Site r × Site r) (Site r × Site r) ℂ
  | (some (some k₁, b₁), some (some k₂, b₂)), (some (some k₁', b₁'), some (some k₂', b₂')) =>
    if b₁ = b₁' ∧ b₂ = b₂' then h (k₁, k₂) (k₁', k₂') else 0
  | _, _ => 0

/-- `(ι₂ ⊗ ι₂)(y)` for `y ∈ M₂(ℂ) ⊗ M₂(ℂ)`. -/
def iota22 (y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Site r × Site r) (Site r × Site r) ℂ
  | (some (o₁, b₁), some (o₂, b₂)), (some (o₁', b₁'), some (o₂', b₂')) =>
    if o₁ = o₁' ∧ o₂ = o₂' then y (b₁, b₂) (b₁', b₂') else 0
  | _, _ => 0

/-- `P_A = |A⟩⟨A|`. -/
def projA : Matrix (Site r) (Site r) ℂ := fun s t => if s = none ∧ t = none then 1 else 0

/-- `P_B = 1 − P_A`, the projection onto `𝓗_B`. -/
def projB : Matrix (Site r) (Site r) ℂ := 1 - projA

/-- The XY projection `q = |11⟩⟨11| + ½(|01⟩ − |10⟩)(⟨01| − ⟨10|)` (Eq. (S60)). -/
def qXY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun s t =>
  (if s = (1, 1) ∧ t = (1, 1) then 1 else 0) +
    (1 / 2 : ℂ) * ((if s = (0, 1) then 1 else if s = (1, 0) then -1 else 0) *
      (if t = (0, 1) then 1 else if t = (1, 0) then -1 else 0))

/-- On-site term `h̃⁽¹⁾ = ι_r(h⁽¹⁾)` (Eq. (S61)). -/
def hTilde₁ (h₁ : Matrix (Fin r) (Fin r) ℂ) : Matrix (Site r) (Site r) ℂ := iotaR h₁

/-- Two-site term `h̃⁽²⁾ = (ι_r ⊗ ι_r)(h⁽²⁾) + (ι₂ ⊗ ι₂)(q) + 2(P_A ⊗ P_B + P_B ⊗ P_A)`
(Eq. (S61)). -/
def hTilde₂ (h₂ : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) :
    Matrix (Site r × Site r) (Site r × Site r) ℂ :=
  iotaR2 h₂ + iota22 qXY + (2 : ℂ) • (kroneckerMap (· * ·) projA projB +
    kroneckerMap (· * ·) projB projA)

/-- The chain `F = {H̃_I}` of Eq. (S62) built from `h⁽¹⁾, h⁽²⁾`. -/
def constrDyn (h₁ : Matrix (Fin r) (Fin r) ℂ) (h₂ : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) :
    Dyn ℤ (Site r) :=
  chainDyn (hTilde₁ h₁) (hTilde₂ h₂)

/-- `K_N` on `{1, …, N}` with open boundary conditions (Eq. (S56)). -/
def KN (h₁ : Matrix (Fin r) (Fin r) ℂ) (h₂ : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) (N : ℕ) :
    Obs (Fin r) (Finset.Icc (1 : ℤ) N) :=
  (chainDyn h₁ h₂).ham (Finset.Icc (1 : ℤ) N)

/-- The product state `ω_A = ⊗|A⟩` (Eq. (S65)). -/
def omegaA : Functional ℤ (Site r) := Functional.productBasis none

/-- `P^A_i`, the projection `|A⟩⟨A|` at site `i`. -/
def projAAt (i : ℤ) : LocObs ℤ (Site r) := ⟨{i}, single i projA⟩

/-- The XY system `(Q, τ_q, δ_q)` on the qubit chain: nearest-neighbour term `q`, no on-site term
(Section 3.2). -/
def xyDyn : Dyn ℤ (Fin 2) := chainDyn 0 qXY

/-- The product state `ν = ⊗|0⟩` (Eq. (S66)). -/
def nu : Functional ℤ (Fin 2) := Functional.productBasis 0

end BulkSpectralGap


