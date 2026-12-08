-- Prove2me | Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
-- name    : TransducerLCU_Transducer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:07.488651+00:00
-- url     : https://prove2.me/theorems/a9b1aa04-4b32-593d-9346-6227cfa121c4
-- title:
--   Transducers $S=[D,E;B,T]$, catalyst maps, $w(S)=\|\Gamma\|^2$ and the resolvent norm $K(S)=\|(I-T)^{-1}\|$
-- statement:
--   Let $H_{\mathrm{pub}}$, $H_{\mathrm{priv}}$ be finite-dimensional (coordinate spaces $\mathbb C^\iota$, $\mathbb C^\kappa$). A unitary $S$ on $H_{\mathrm{pub}}\oplus H_{\mathrm{priv}}$ is a **transducer** of a linear map $V:H_{\mathrm{pub}}\to H_{\mathrm{pub}}$ with **catalyst map** $\Gamma:H_{\mathrm{pub}}\to H_{\mathrm{priv}}$ if $S(\psi\oplus\Gamma\psi)=V\psi\oplus\Gamma\psi$ for every $\psi$ (Definition 2.5, Eq. (10)). Only linearity of $V$ is assumed.
--
--   The block form is $S=\begin{pmatrix}D&E\\B&T\end{pmatrix}$ (Eq. (13)). The transduction complexity is $w(S)=\|\Gamma\|^2$ for the specified catalyst map (Eq. (11)), and $K(S)=\|(I-T)^{-1}\|$ (Eq. (14)), used only when $I-T$ is invertible. Operator norms are spectral norms; $\|v\|$ of a vector is the Euclidean norm.
-- source:
--   arXiv:2609.40073v1, Definition 2.5, Eqs. (10)-(11), pp. 11-12; Lemma 2.7, Eqs. (13)-(14), p. 12

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace TransducerLCU

/-!
# Transducers, catalyst maps, `w(S)` and the resolvent norm `K(S)`

An, Dong, Shao, Zhang, Zhao, *Transducer-based linear combination of unitaries: theory and
applications*, arXiv:2609.40073v1, Definition 2.5 and Eq. (11), p. 11–12; Lemma 2.7, Eqs. (13)–(14),
p. 12.

The public space `H_pub` and the private space `H_priv` are the finite-dimensional coordinate spaces
`ι → ℂ` and `κ → ℂ` (any finite index types, the empty one included); `H_pub ⊕ H_priv` is indexed by
`ι ⊕ κ`. Linear maps are matrices. All operator norms are spectral norms (`Matrix.Norms.L2Operator`).

* A unitary `S` on `H_pub ⊕ H_priv` is a **transducer** of a linear map `V : H_pub → H_pub` with
  **catalyst map** `Γ : H_pub → H_priv` when `S (ψ ⊕ Γψ) = Vψ ⊕ Γψ` for every `ψ` (Eq. (10)). As
  matrices: `S * [1; Γ] = [V; Γ]`. Only linearity of `V` is assumed (its unitarity is Lemma 2.7).
* The block form `S = [D, E; B, T]` (Eq. (13)): `D : pub → pub`, `E : priv → pub`, `B : pub → priv`,
  `T : priv → priv`.
* `w(S) = ‖Γ‖²` (Eq. (11)) for the specified catalyst map `Γ`; `K(S) = ‖(I − T)⁻¹‖` (Eq. (14)),
  meaningful when `I − T` is invertible (every statement using it carries that hypothesis).
* The Euclidean norm of a vector `v : n → ℂ` is `vnorm v = (Σ |v_i|²)^{1/2}`.
-/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Euclidean norm `‖v‖ = (Σᵢ |vᵢ|²)^{1/2}` of a coordinate vector. -/
def vnorm {n : Type} [Fintype n] (v : n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- The public–public block `D` of `S = [D, E; B, T]` (Eq. (13)). -/
def dBlock (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix ι ι ℂ := S.toBlocks₁₁

/-- The private-to-public block `E` of `S = [D, E; B, T]` (Eq. (13)). -/
def eBlock (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix ι κ ℂ := S.toBlocks₁₂

/-- The public-to-private block `B` of `S = [D, E; B, T]` (Eq. (13)). -/
def bBlock (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix κ ι ℂ := S.toBlocks₂₁

/-- The private–private block `T` of `S = [D, E; B, T]` (Eq. (13)). -/
def tBlock (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : Matrix κ κ ℂ := S.toBlocks₂₂

/-- **Transducer** (Definition 2.5, Eq. (10)): `S` is unitary and `S (ψ ⊕ Γψ) = Vψ ⊕ Γψ` for every
public vector `ψ`, i.e. `S * [1; Γ] = [V; Γ]` as matrices. `V` is the public action and `Γ` the
catalyst map. -/
def IsTransducer (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ) : Prop :=
  S ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ ∧
    S * Matrix.fromRows (1 : Matrix ι ι ℂ) Γ = Matrix.fromRows V Γ

/-- The transduction complexity `w(S) = ‖Γ‖²` for the catalyst map `Γ` (Eq. (11)). -/
def wComplexity (Γ : Matrix κ ι ℂ) : ℝ := ‖Γ‖ ^ 2

/-- The resolvent norm `K(S) = ‖(I − T)⁻¹‖` (Eq. (14)). Used only under the hypothesis that `I − T`
is invertible. -/
def resolventNorm (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : ℝ := ‖(1 - tBlock S)⁻¹‖

end TransducerLCU


