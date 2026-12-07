-- Prove2me | Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
-- name    : OpCharQT_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:09.49347+00:00
-- url     : https://prove2.me/theorems/2ef1f5d9-651c-5e95-9dba-419ce5e393c9
-- title:
--   Target correlation matrices $K_\mu$, $M^{(r)}$, $C^{(r)}_\mu$ of the qubit group generator experiment
-- statement:
--   The correlation data of the qubit group generator experiment are $4\times4$ real matrices whose rows are indexed by Alice's observables $A_0,A_1,A_2,A_3$ and columns by Bob's $B_0,B_1,B_2,B_3$, with $A_3=B_3=\mathbb 1$ the unit (index $3$ last). Erwin's outcomes are $\mu\in\mathbb Z_2^2$; bitwise XOR is addition in $\mathbb Z_2\times\mathbb Z_2$.
--
--   1. The correction matrices $K_{00}=\mathbb 1_4$, $K_{01}=\mathrm{diag}(1,-1,-1,1)$, $K_{10}=\mathrm{diag}(-1,1,-1,1)$, $K_{11}=K_{01}K_{10}$, and $\vartheta(\vec\mu)=\bigoplus_i\mu_i$.
--   2. The rotations
--   $$R^z_\theta=\begin{pmatrix}\cos\theta&\sin\theta&0\\-\sin\theta&\cos\theta&0\\0&0&1\end{pmatrix},\qquad R^x_\theta=\begin{pmatrix}1&0&0\\0&\cos\theta&\sin\theta\\0&-\sin\theta&\cos\theta\end{pmatrix},$$
--   the block matrix $R\oplus 1$, $M^{(0)}=\mathrm{diag}(1,-1,1,1)$, $M^{(1)}=(R^z_\theta\oplus1)M^{(0)}$, $M^{(2)}=(R^x_\theta\oplus1)M^{(0)}$.
--   3. The target correlations $C^{(r)}_\mu=K_\mu M^{(r)}$ (Eq. (1)) and, for the zero-padded setting $\vec 0_{n_1}\circ r\circ\vec 0_{n_2}$ with outcomes $\vec m_1\circ\mu\circ\vec m_2$, the level-$N$ target $C^{(\vec\zeta)}_{\vec\mu}=K_{\vartheta(\vec m_1)}C^{(r)}_\mu K_{\vartheta(\vec m_2)}$ (Condition 1).
--   4. The CHSH combination $C_{st}+C_{st'}+C_{s't}-C_{s't'}$ of a correlation matrix for settings $s,s',t,t'\in\mathbb Z_3$.
--   5. The matrices $O^{(r)}_\mu=C^{(r)}_\mu C^{(0)}_{00}=K_\mu M^{(r)}M^{(0)}$ and their ordered products $O^{(r_1)}_{\mu_1}\cdots O^{(r_N)}_{\mu_N}$ (Theorem 16, first entry leftmost).
--
--   These matrices are the targets of every level of the teleportation hierarchy and the matrices the effective teleportation maps act by.
--
--   **Formalization Note** $\mu=(a,b)\in$ `ZMod 2 × ZMod 2`, the paper's $\mu=01$ being $(0,1)$; $K_\mu$ is the diagonal matrix with entries $k_{10}(\nu)^a k_{01}(\nu)^b$.
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Sec. II A, p. 3 (Eq. (1)); Sec. III A, p. 4; Condition 1, p. 4; Theorem 16, p. 11

import Mathlib

set_option autoImplicit false

/-!
# Target correlation matrices of the qubit group generator experiment

Dmello, Xu, Renou, Gross, *An operational characterization of finite-dimensional quantum
theory*, arXiv:2610.03694v2, Sec. II A (p. 3) and Sec. III A–B (p. 4).

Index conventions (main text, p. 3): rows of a correlation matrix are Alice's observables
`A₀, A₁, A₂, A₃` (`A₃ = 1`, the unit, LAST), columns are Bob's `B₀, B₁, B₂, B₃` (`B₃ = 1`).
Erwin's outcomes are `μ ∈ ℤ₂²`, written `μ = (μ₁, μ₂) : ZMod 2 × ZMod 2`, so the paper's
`μ = 01` is `(0, 1)` and `μ = 10` is `(1, 0)`. Bitwise XOR is addition in `ZMod 2 × ZMod 2`.
-/

noncomputable section

namespace OpCharQT

open Matrix

/-- Erwin's outcome alphabet `ℤ₂²` with bitwise XOR as addition. -/
abbrev Z22 := ZMod 2 × ZMod 2

/-- The diagonal of `K₀₁ = diag(1, −1, −1, 1)` (p. 3). -/
def k01 : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The diagonal of `K₁₀ = diag(−1, 1, −1, 1)` (p. 3). -/
def k10 : Fin 4 → ℝ := ![-1, 1, -1, 1]

/-- The correction matrices `K_μ` (p. 3): `K₀₀ = 1₄`, `K₀₁ = diag(1,−1,−1,1)`,
`K₁₀ = diag(−1,1,−1,1)`, `K₁₁ = K₀₁ K₁₀`. For `μ = (a, b)` this is the diagonal matrix with
entries `k10ᵃ · k01ᵇ`. -/
def K (μ : Z22) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun ν => k10 ν ^ μ.1.val * k01 ν ^ μ.2.val

/-- `ϑ(μ⃗) = ⊕ᵢ μᵢ` (p. 4): the XOR of a list of outcomes. -/
def vartheta (l : List Z22) : Z22 := l.sum

/-- The rotation `R^z_θ` about the `z`-axis (p. 3), with the paper's sign convention. -/
def Rz (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The rotation `R^x_θ` about the `x`-axis (p. 3), with the paper's sign convention. -/
def Rx (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, Real.sin θ; 0, -Real.sin θ, Real.cos θ]

/-- The block matrix `(R 0; 0 1)` with a `3 × 3` block `R` on the first three indices and `1` in
the last (unit) position. -/
def blockR (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if hi : (i : ℕ) < 3 then
    if hj : (j : ℕ) < 3 then R ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else if (j : ℕ) < 3 then 0 else 1

/-- `M⁽⁰⁾ = diag(1, −1, 1, 1)` (p. 3). -/
def M0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, 1]

/-- `M⁽⁰⁾`, `M⁽¹⁾ = (R^z_θ ⊕ 1) M⁽⁰⁾`, `M⁽²⁾ = (R^x_θ ⊕ 1) M⁽⁰⁾` (p. 3). -/
def M (θ : ℝ) (r : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![M0, blockR (Rz θ) * M0, blockR (Rx θ) * M0] r

/-- The target correlation matrices `C⁽ʳ⁾_μ := K_μ M⁽ʳ⁾` of Eq. (1), p. 3. -/
def C (θ : ℝ) (r : Fin 3) (μ : Z22) : Matrix (Fin 4) (Fin 4) ℝ := K μ * M θ r

/-- Condition 1, item 2 (p. 4): for the zero-padded setting `0_{n₁} ∘ r ∘ 0_{n₂}` and outcomes
`m₁ ∘ μ ∘ m₂` the target is `C^{(ζ)}_μ := K_{ϑ(m₁)} C⁽ʳ⁾_μ K_{ϑ(m₂)}`. -/
def corrTarget (θ : ℝ) (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  K (vartheta m₁) * C θ r μ * K (vartheta m₂)

/-- The CHSH combination `C_{st} + C_{st'} + C_{s't} − C_{s't'}` of a correlation matrix for
Alice settings `s, s'` and Bob settings `t, t'` in `ℤ₃` (the non-unit indices). -/
def chshMat (Cm : Matrix (Fin 4) (Fin 4) ℝ) (s s' t t' : Fin 3) : ℝ :=
  Cm s.castSucc t.castSucc + Cm s.castSucc t'.castSucc + Cm s'.castSucc t.castSucc
    - Cm s'.castSucc t'.castSucc

/-- The matrices `O⁽ʳ⁾_μ := C⁽ʳ⁾_μ C⁽⁰⁾₀₀ = K_μ M⁽ʳ⁾ M⁽⁰⁾` of Theorem 16 (p. 10–11). -/
def Omat (θ : ℝ) (r : Fin 3) (μ : Z22) : Matrix (Fin 4) (Fin 4) ℝ := C θ r μ * C θ 0 0

/-- `O⁽ʳ⃗⁾_μ⃗ = ∏_{i=1}^{len} O^{(rᵢ)}_{μᵢ}` (Theorem 16, p. 11): the first list entry stands
leftmost. -/
def OmatList (θ : ℝ) : List (Fin 3 × Z22) → Matrix (Fin 4) (Fin 4) ℝ
  | [] => 1
  | x :: l => Omat θ x.1 x.2 * OmatList θ l

end OpCharQT


