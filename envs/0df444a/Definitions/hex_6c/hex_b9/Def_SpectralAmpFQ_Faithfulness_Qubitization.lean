-- Prove2me | Definitions.hex_6c.hex_b9.Def_SpectralAmpFQ_Faithfulness_Qubitization
-- name    : SpectralAmpFQ_Faithfulness_Qubitization
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:18:04.282839+00:00
-- url     : https://prove2.me/theorems/6cb9b074-a5f0-5a2c-914a-75183285f7a0
-- title:
--   Rectangular block encodings (Eq. (59)), the qubitization block $\mathrm{Be}$ of Eq. (60) and the walk $W$ of Eq. (61)
-- statement:
--   All spaces are finite-dimensional complex spaces $\mathbb C^S$.
--
--   - **Block encoding (Eq. (59)).** $U$ is a unitary on $\mathbb C^K$, $\iota_{\mathrm{in}}:\mathbb C^S\to\mathbb C^K$ and $\iota_{\mathrm{out}}:\mathbb C^{S'}\to\mathbb C^K$ are isometries ($\iota^\dagger\iota=I$; they play the roles of the zero-string embeddings onto the ranges of $\Pi_m$ and $\Pi_l$), $\lambda>0$, and
--   $$\iota_{\mathrm{out}}^\dagger\,U\,\iota_{\mathrm{in}}=O/\lambda .$$
--   Input and output spaces may differ, so $O:\mathbb C^S\to\mathbb C^{S'}$ may be rectangular.
--   - **Reflected term.** $\mathrm{Be}[T_2(\mathrm{Be}[O/\lambda])]=U^\dagger(2\iota_{\mathrm{out}}\iota_{\mathrm{out}}^\dagger-I)U$, one reflection about the output flag. Its $\iota_{\mathrm{in}}$-compression is $T_2(O/\lambda)=2(O/\lambda)^\dagger(O/\lambda)-I$.
--   - **Select.** $\sum_\alpha|\alpha\rangle\langle\alpha|\otimes R_\alpha$ on $\mathbb C^\iota\otimes\mathbb C^K$.
--   - **Qubitization block (Eq. (60)).** $\mathrm{Be}=(\mathrm{PREP}^\dagger\otimes I)\big(\sum_\alpha|\alpha\rangle\langle\alpha|\otimes R_\alpha\big)(\mathrm{PREP}\otimes I)$.
--   - **Input embedding.** $|a_0\rangle\otimes\iota_{\mathrm{in}}:\mathbb C^S\to\mathbb C^\iota\otimes\mathbb C^K$, where $a_0$ is the zero state of the $\alpha$ register. $\Pi_{\mathrm{all}}$ is the projector onto its range.
--   - **Walk (Eq. (61)).** $W=(2\Pi_{\mathrm{all}}-I)\,B$.
--
--   **Formalization Note** The ancilla-zero projectors of (59) are encoded by isometries; the zero-string embeddings are a special case. The operators are matrices indexed by `ι × K`, with the $\alpha$ register first.
-- source:
--   arXiv:2607.15358v1, Section IV.A, Eqs. (59)-(61), p. 9

import Mathlib

set_option autoImplicit false

open scoped Matrix Kronecker

noncomputable section

/-!
# Rectangular block encodings and the qubitization step built from them

arXiv:2607.15358v1, Section IV.A, Eqs. (59)-(61), p. 9.

* `IsRectBlockEncoding U ιin ιout lam O` (Eq. (59)): `U` is a unitary on a finite space `K`,
  `ιin : S → K` and `ιout : S' → K` are isometries (the ancilla-zero embeddings onto the ranges of
  `Π_m` and `Π_l`), `lam > 0`, and `ιout† U ιin = O / lam`. The input and output spaces may differ
  (rectangular `O : ℂ^S → ℂ^{S'}`).
* `reflTerm U ιout = U† (2 ιout ιout† - I) U`: the block encoding `Be[T₂(Be[O/λ])]` of
  `T₂(O/λ) = 2 (O/λ)†(O/λ) - I` obtained by one reflection about the output flag (one step of
  oblivious amplitude amplification); its `ιin`-compression is `T₂(O/λ)`.
* `selectOp R = Σ_α |α⟩⟨α| ⊗ R α` on `ℂ^ι ⊗ ℂ^K` (index `(α, k)`).
* `beOp PREP R = (PREP† ⊗ I) (Σ_α |α⟩⟨α| ⊗ R α) (PREP ⊗ I)` (Eq. (60)).
* `inEmb a0 ιin = |a0⟩ ⊗ ιin : ℂ^S → ℂ^ι ⊗ ℂ^K`; `Π_all = inEmb inEmb†`.
* `walkOp a0 ιin B = (2 Π_all - I) B` (Eq. (61)).
-/

namespace SpectralAmpFQ.Faithfulness

/-- Eq. (59): `U` block-encodes `O / lam` between the isometric embeddings `ιin` (input, `Π_m`)
and `ιout` (output, `Π_l`): `U` unitary, `ιin† ιin = I`, `ιout† ιout = I`, `0 < lam` and
`ιout† U ιin = lam⁻¹ O`. -/
def IsRectBlockEncoding {K S S' : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] (U : Matrix K K ℂ) (ιin : Matrix K S ℂ) (ιout : Matrix K S' ℂ)
    (lam : ℝ) (O : Matrix S' S ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup K ℂ ∧ ιinᴴ * ιin = 1 ∧ ιoutᴴ * ιout = 1 ∧ 0 < lam ∧
    ιoutᴴ * U * ιin = ((lam⁻¹ : ℝ) : ℂ) • O

/-- `Be[T₂(Be[O/λ])] = U† (2 ιout ιout† - I) U` (the reflected block encoding of Eq. (60)). -/
def reflTerm {K S' : Type*} [Fintype K] [DecidableEq K] [Fintype S'] (U : Matrix K K ℂ)
    (ιout : Matrix K S' ℂ) : Matrix K K ℂ :=
  Uᴴ * ((2 : ℂ) • (ιout * ιoutᴴ) - 1) * U

/-- `Σ_α |α⟩⟨α| ⊗ R α` on `ℂ^ι ⊗ ℂ^K` (the controlled block encodings of Eq. (60)). -/
def selectOp {ι K : Type*} [DecidableEq ι] (R : ι → Matrix K K ℂ) : Matrix (ι × K) (ι × K) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then R x.1 x.2 y.2 else 0

/-- `(PREP† ⊗ I) (Σ_α |α⟩⟨α| ⊗ R α) (PREP ⊗ I)` (Eq. (60)). -/
def beOp {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (PREP : Matrix ι ι ℂ) (R : ι → Matrix K K ℂ) : Matrix (ι × K) (ι × K) ℂ :=
  (PREPᴴ ⊗ₖ (1 : Matrix K K ℂ)) * selectOp R * (PREP ⊗ₖ (1 : Matrix K K ℂ))

/-- The input embedding `|a0⟩ ⊗ ιin : ℂ^S → ℂ^ι ⊗ ℂ^K` (all signal registers in their zero
state). -/
def inEmb {ι K S : Type*} [DecidableEq ι] (a0 : ι) (ιin : Matrix K S ℂ) :
    Matrix (ι × K) S ℂ :=
  Matrix.of fun x s => if x.1 = a0 then ιin x.2 s else 0

/-- The walk operator `W = (2 Π_all - I) B`, `Π_all = inEmb inEmb†` (Eq. (61)). -/
def walkOp {ι K S : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype S]
    (a0 : ι) (ιin : Matrix K S ℂ) (B : Matrix (ι × K) (ι × K) ℂ) : Matrix (ι × K) (ι × K) ℂ :=
  ((2 : ℂ) • (inEmb a0 ιin * (inEmb a0 ιin)ᴴ) - 1) * B

end SpectralAmpFQ.Faithfulness


