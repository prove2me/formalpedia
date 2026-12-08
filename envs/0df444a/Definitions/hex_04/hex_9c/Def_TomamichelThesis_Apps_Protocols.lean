-- Prove2me | Definitions.hex_04.hex_9c.Def_TomamichelThesis_Apps_Protocols
-- name    : TomamichelThesis_Apps_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:22.053554+00:00
-- url     : https://prove2.me/theorems/049c7b10-20f4-5b52-9d87-6532fced67c6
-- title:
--   Classical-quantum states, information reconciliation (p_err, m^ε, m̄^ε) and randomness extraction (Δ(S|E), ℓ^ε)
-- statement:
--   Operational quantities of Sections 8.1 and 8.2.
--
--   * $\rho_{ZB}$ is classical on $Z$ if it is block diagonal in the basis $\{|z\rangle\}$ of $\mathcal H_Z$, $\rho_{ZB}=\sum_z|z\rangle\langle z|\otimes P_Z(z)\rho^z_B$ (8.1); the block $P_Z(z)\rho^z_B$ is $\langle z|\rho_{ZB}|z\rangle$.
--   * A POVM is a family of positive operators summing to the identity (Definition 2.3, p. 40).
--   * Information reconciliation (p. 128): a protocol $\mathcal P=\{e,\mathcal D\}$ is an encoder $e:\mathcal Z\to\mathcal M$ into a message register of dimension $d_M$ and a POVM $\mathcal D=\{D_{z'}\}_{z'\in\mathcal Z}$ on $\mathcal H_B\otimes\mathcal H_M$; $p_{\rm err}(\mathcal P,\rho_{ZB})=1-\sum_zP(z)\operatorname{tr}(D_z(\rho^z_B\otimes|e(z)\rangle\langle e(z)|_M))$; $m^\varepsilon(Z|B)_\rho=\min\{\log d_M:\exists\mathcal P,\ p_{\rm err}(\mathcal P,\rho_{ZB})\le\varepsilon\}$; and $\bar m^\varepsilon(Z|B)_\rho=\frac1nm^\varepsilon(Z^n|B^n)_\rho$ for $\rho_{Z^nB^n}=\rho_{ZB}^{\otimes n}$ (p. 129).
--   * Randomness extraction (p. 132): $\rho^f_{SE}=\sum_z|f(z)\rangle\langle f(z)|_S\otimes P_Z(z)\rho^z_E$; $\Delta(S|E)_\rho=\min_{\sigma_E\in\mathcal S_=(\mathcal H_E)}D(\rho_{SE},\pi_S\otimes\sigma_E)$ with $\pi_S=1_S/d_S$ and $D$ the generalized trace distance; a protocol is a seed distribution $P_F$ and a family of functions $f:\mathcal Z\to\mathcal S$; it is ε-good if $\sum_fP_F(f)\Delta(S|E)_{\rho^f}\le\varepsilon$; $\ell^\varepsilon(Z|E)_\rho=\max\{\log d_S:\text{some ε-good protocol}\}$.
--
--   **Formalization Note** The message register is $\mathbb C^d$ (`Fin d`), the seed register `Fin k`, the output register `Fin d_S`. $m^\varepsilon$ is an infimum and $\ell^\varepsilon$ a supremum in $[-\infty,+\infty]$ of numbers $\log_2d$, $d\in\mathbb N$; they equal the thesis's minimum and maximum whenever those exist (a nonempty set of such numbers attains its infimum, a nonempty bounded one its supremum). With no admissible protocol they are $+\infty$ and $-\infty$. $\Delta$'s minimum over the compact set of normalized $\sigma_E$ is written as an infimum.
-- source:
--   Marco Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Definition 2.3, Sections 8.1.1, 8.1.2 and 8.2, pp. 40, 128-129, 132

import Mathlib
import Definitions.hex_8c.hex_79.Def_TomamichelThesis_Apps_Basic

set_option autoImplicit false

open Matrix ComplexOrder

noncomputable section

/-!
# Classical-quantum states, information reconciliation (`m^ε`, `m̄^ε`) and randomness extraction
(`Δ(S|E)`, `ℓ^ε`) (Tomamichel, arXiv:1203.2142v2, Sections 8.1.1, 8.1.2 and 8.2, pp. 128–132)

* An operator `ρ_ZB` on `H_Z ⊗ H_B` (index `z × b`, `{|z⟩}` the standard basis of `H_Z`) is
  *classical on `Z`* if it is block diagonal in `z`: `ρ_ZB = ∑_z |z⟩⟨z|_Z ⊗ ρ_ZB(z)`, where the
  block `ρ_ZB(z) = P_Z(z) ρ^z_B` of (8.1) is `blockOf ρ z`.
* A message register `M` of dimension `d_M = d` is `Fin d`; an encoder is a function
  `e : Z → Fin d`; a decoder is a POVM `D = {D_{z'}}_{z' ∈ Z}` on `H_B ⊗ H_M` (index `b × Fin d`).
  `errProb` is `p_err(P, ρ_ZB) = 1 − ∑_z P(z) tr(D_z(ρ^z_B ⊗ |e(z)⟩⟨e(z)|_M))` (p. 128).
* `msgLen ε ρ` is `m^ε(Z|B)_ρ = min{log d_M : some protocol with p_err ≤ ε}` (p. 128) and
  `perRoundMsgLen ε ρ n` is `m̄^ε(Z|B)_ρ = (1/n) m^ε(Zⁿ|Bⁿ)` for `ρ_{ZⁿBⁿ} = ρ_ZB^{⊗n}` (p. 129).
* `applyFun f ρ` is `ρ^f_SE = ∑_z |f(z)⟩⟨f(z)|_S ⊗ P_Z(z) ρ^z_E` (index `s × e`);
  `distUniform` is `Δ(S|E)_ρ = min_{σ_E ∈ S=(H_E)} D(ρ_SE, π_S ⊗ σ_E)` with `π_S = 1_S / d_S`;
  `extractLen ε ρ` is `ℓ^ε(Z|E)_ρ = max{log d_S : some ε-good protocol}` (p. 132), where a
  protocol is a seed distribution `P_F` on a finite seed set `Fin k` and a family of functions
  `f_i : Z → S = Fin d_S`, and it is ε-good if `∑_i P_F(i) Δ(S|E)_{ρ^{f_i}} ≤ ε`.
* `msgLen` and `extractLen` are an infimum and a supremum in `[−∞, +∞]` of sets of numbers
  `log d`, `d ∈ ℕ`; such a set is attained when it is nonempty (resp. nonempty and bounded), so
  they are the thesis's minimum and maximum. The empty set has infimum `+∞` and supremum `−∞`.
-/

namespace TomamichelThesis.Apps

/-- `ρ_ZB` is classical on `Z` (block diagonal in the standard basis of `H_Z`). -/
def IsClassicalOn {z b : Type} (ρ : Matrix (z × b) (z × b) ℂ) : Prop :=
  ∀ (x x' : z) (i j : b), x ≠ x' → ρ (x, i) (x', j) = 0

/-- The block `⟨z|ρ_ZB|z⟩ = P_Z(z) ρ^z_B` of an operator on `H_Z ⊗ H_B`. -/
def blockOf {z b : Type} (ρ : Matrix (z × b) (z × b) ℂ) (x : z) : Matrix b b ℂ :=
  Matrix.of fun i j => ρ (x, i) (x, j)

/-- The rank-one projector `|m⟩⟨m|` onto a standard basis vector. -/
def basisProj {κ : Type} [DecidableEq κ] (m : κ) : Matrix κ κ ℂ :=
  Matrix.of fun i j => if i = m ∧ j = m then 1 else 0

/-- A POVM `{D_k}_{k ∈ κ}` on `H` (Definition 2.3, p. 40, PDF 46): positive operators summing to
`1_H`. -/
def IsPOVM {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] (D : κ → Matrix ι ι ℂ) : Prop :=
  (∀ k, (D k).PosSemidef) ∧ ∑ k, D k = 1

/-- The error probability (p. 128, PDF 134) of the information reconciliation protocol
`P = {e, D}` with encoder `e : Z → M = Fin d` and decoding POVM `D = {D_{z'}}` on `H_B ⊗ H_M`:
`p_err(P, ρ_ZB) = 1 − ∑_z P(z) tr(D_z(ρ^z_B ⊗ |e(z)⟩⟨e(z)|_M))`. -/
def errProb {z b : Type} [Fintype z] [Fintype b] {d : ℕ} (ρ : Matrix (z × b) (z × b) ℂ)
    (e : z → Fin d) (D : z → Matrix (b × Fin d) (b × Fin d) ℂ) : ℝ :=
  1 - ∑ x, (D x * Matrix.kroneckerMap (· * ·) (blockOf ρ x) (basisProj (e x))).trace.re

/-- The minimal message length `m^ε(Z|B)_ρ := min{m : ∃ P s.t. log d_M = m and p_err(P, ρ_ZB) ≤ ε}`
(p. 128, PDF 134), over all message dimensions `d_M = d`, encoders `e : Z → Fin d` and decoding
POVMs on `H_B ⊗ H_M`. -/
def msgLen {z b : Type} [Fintype z] [Fintype b] [DecidableEq b] (ε : ℝ)
    (ρ : Matrix (z × b) (z × b) ℂ) : EReal :=
  sInf {m : EReal | ∃ (d : ℕ) (e : z → Fin d) (D : z → Matrix (b × Fin d) (b × Fin d) ℂ),
    IsPOVM D ∧ errProb ρ e D ≤ ε ∧ m = ((Real.logb 2 d : ℝ) : EReal)}

/-- The minimal message length per round `m̄^ε(Z|B)_ρ = (1/n) m^ε(Zⁿ|Bⁿ)_ρ` for the i.i.d. state
`ρ_{ZⁿBⁿ} = ρ_ZB^{⊗n}` (p. 129, PDF 135). -/
def perRoundMsgLen {z b : Type} [Fintype z] [Fintype b] [DecidableEq b] (ε : ℝ)
    (ρ : Matrix (z × b) (z × b) ℂ) (n : ℕ) : EReal :=
  ((1 / (n : ℝ) : ℝ) : EReal) * msgLen ε (jointPow ρ n)

/-- The state `ρ^f_SE = ∑_z |f(z)⟩⟨f(z)|_S ⊗ P_Z(z) ρ^z_E` produced when `f : Z → S` is applied to
the `Z` register of `ρ_ZE` (p. 132, PDF 138); index `s × e`. -/
def applyFun {z e s : Type} [Fintype z] [DecidableEq s] (f : z → s)
    (ρ : Matrix (z × e) (z × e) ℂ) : Matrix (s × e) (s × e) ℂ :=
  ∑ x, Matrix.kroneckerMap (· * ·) (basisProj (f x)) (blockOf ρ x)

/-- `π_S ⊗ σ_E` with `π_S = 1_S / d_S` the maximally mixed state on `S`. -/
def uniformTensor {s e : Type} [Fintype s] [DecidableEq s] (σ : Matrix e e ℂ) :
    Matrix (s × e) (s × e) ℂ :=
  Matrix.kroneckerMap (· * ·) ((1 / (Fintype.card s : ℂ)) • (1 : Matrix s s ℂ)) σ

/-- `Δ(S|E)_ρ := min_{σ_E} D(ρ_SE, π_S ⊗ σ_E)` over all `σ_E ∈ S=(H_E)` (p. 132, PDF 138), with
`D` the generalized trace distance; the minimum is written as an infimum. -/
def distUniform {s e : Type} [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : Matrix (s × e) (s × e) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ σ : Matrix e e ℂ, IsNormalized σ ∧ x = genTraceDist ρ (uniformTensor σ)}

/-- The maximal extractable randomness
`ℓ^ε(Z|E)_ρ := max{ℓ : ∃ P s.t. log d_S = ℓ and ∑_f P_F(f) Δ(S|E)_{ρ^f} ≤ ε}` (p. 132, PDF 138):
a protocol `P` is a probability distribution `P_F` on a finite seed set `Fin k` and a family
`F i : Z → S = Fin d_S` of functions. -/
def extractLen {z e : Type} [Fintype z] [Fintype e] [DecidableEq e] (ε : ℝ)
    (ρ : Matrix (z × e) (z × e) ℂ) : EReal :=
  sSup {l : EReal | ∃ (d k : ℕ) (P : Fin k → ℝ) (F : Fin k → z → Fin d),
    (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1 ∧ ∑ i, P i * distUniform (applyFun (F i) ρ) ≤ ε ∧
      l = ((Real.logb 2 d : ℝ) : EReal)}

end TomamichelThesis.Apps


