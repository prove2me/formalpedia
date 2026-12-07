-- Prove2me | Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries
-- name    : QaryBPQM_Unitaries
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:21.6699+00:00
-- url     : https://prove2.me/theorems/cdbf8598-366a-5a35-8f2a-c4b6de152765
-- title:
--   The BPQM check-node unitary $U^{\boxplus}$ and bit-node unitary $U^{\circledast}_{\lambda_1,\lambda_2}$
-- statement:
--   The operators of Section III-A act on two qudits, $\mathbb C^q\otimes\mathbb C^q$.
--
--   1. $\tilde U^{\boxplus}=\sum_{j,j'}\big(|v_{j+j'}\rangle\otimes|v_{-j'}\rangle\big)\big(\langle v_j|\otimes\langle v_{j'}|\big)$, so that $\tilde U^{\boxplus}(|v_j\rangle\otimes|v_{j'}\rangle)=|v_{j+j'}\rangle\otimes|v_{-j'}\rangle$ (Eq. (2)).
--   2. $F$ is the DFT matrix with $F|j\rangle=|v_j\rangle$, SWAP exchanges the two registers, and the **check-node unitary** is $U^{\boxplus}=(I\otimes F^\dagger)\,\mathrm{SWAP}\,\tilde U^{\boxplus}$.
--   3. $U_+=\sum_{j,j'}\big(|v_{j+j'}\rangle\otimes|v_{j'}\rangle\big)\big(\langle v_j|\otimes\langle v_{j'}|\big)$.
--   4. For lists $\lambda_1,\lambda_2$: $|\tilde\zeta_k\rangle=\sum_j\sqrt{\lambda^{(1)}_{k-j}\lambda^{(2)}_j}\,|v_j\rangle$ and $|\zeta_k\rangle=|\tilde\zeta_k\rangle/\||\tilde\zeta_k\rangle\|$.
--   5. $U^k_{\lambda_1,\lambda_2}=I$ if $|\zeta_k\rangle=|0\rangle$, and otherwise the Householder reflection $I-2|\zeta'_k\rangle\langle\zeta'_k|$ with $|\zeta'_k\rangle=(|\zeta_k\rangle-|0\rangle)/\||\zeta_k\rangle-|0\rangle\|$.
--   6. $U^{\mathrm{control}}_{\lambda_1,\lambda_2}=\sum_k|v_k\rangle\langle v_k|\otimes U^k_{\lambda_1,\lambda_2}$ and the **bit-node unitary** is $U^{\circledast}_{\lambda_1,\lambda_2}=U^{\mathrm{control}}_{\lambda_1,\lambda_2}U_+$.
--
--   The check-node unitary does not depend on the channels; the bit-node unitary depends only on the two eigen lists.
--
--   **Formalization Note** Operators are matrices indexed by $\mathbb Z_q\times\mathbb Z_q$. When $\tilde\zeta_k=0$ (exactly when $\lambda^\circledast_k=0$) the paper's normalization is undefined; Lean's convention $0^{-1}=0$ gives $\zeta_k=0$ and $U^k$ is then the reflection $I-2|0\rangle\langle0|$, which is unitary, and the $k$-th branch does not contribute to Eq. (3).
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Section III-A, Eqs. (2)–(3) (PDF pp. 3–4)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

/-!
# The BPQM check-node and bit-node unitaries

Mandal, Pfister, arXiv:2601.21330v1, Section III-A, Eqs. (2)–(3) (PDF pp. 3–4).

Two-qudit operators act on `ℂ^q ⊗ ℂ^q = ℂ^{ℤ_q × ℤ_q}` and are written as matrices indexed by
`ZMod q × ZMod q`; the Fourier vectors `|v_j⟩` are `fourierVec q j`.
-/

noncomputable section

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix ComplexConjugate

/-- The product vector `|a⟩ ⊗ |b⟩ ∈ ℂ^{ι₁ × ι₂}`. -/
def tensorVec {ι₁ ι₂ : Type} (a : EuclideanSpace ℂ ι₁) (b : EuclideanSpace ℂ ι₂) :
    EuclideanSpace ℂ (ι₁ × ι₂) :=
  WithLp.toLp 2 (fun x => a x.1 * b x.2)

/-- The outer product `|a⟩⟨b|` as a matrix, entries `a_i \overline{b_j}`. -/
def ketbra {ι ι' : Type} (a : EuclideanSpace ℂ ι) (b : EuclideanSpace ℂ ι') : Matrix ι ι' ℂ :=
  fun i j => a i * conj (b j)

/-- A matrix applied to a vector, `U|v⟩`. -/
def matApply {ι ι' : Type} [Fintype ι] (U : Matrix ι' ι ℂ) (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι' :=
  WithLp.toLp 2 (U *ᵥ WithLp.ofLp v)

/-- The computational basis state `|0⟩ ∈ ℂ^q`. -/
def ket0 (q : ℕ) [NeZero q] : EuclideanSpace ℂ (ZMod q) :=
  EuclideanSpace.single 0 1

/-- The DFT matrix `F` with `F|j⟩ = |v_j⟩`, i.e. `F_{i,j} = ⟨i|v_j⟩ = ω^{ij}/√q` (PDF p. 3). -/
def dftMat (q : ℕ) : Matrix (ZMod q) (ZMod q) ℂ :=
  fun i j => fourierFn q j i

/-- The SWAP of two qudits, `SWAP(|a⟩ ⊗ |b⟩) = |b⟩ ⊗ |a⟩` (PDF p. 3). -/
def swapMat (q : ℕ) : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  fun x y => if y = x.swap then 1 else 0

/-- The unitary `Ũ^⊞` of Eq. (2) (PDF p. 3), defined on the Fourier basis by
`Ũ^⊞(|v_j⟩ ⊗ |v_{j'}⟩) = |v_{j+j'}⟩ ⊗ |v_{−j'}⟩`:
`Ũ^⊞ = Σ_{j,j'} (|v_{j+j'}⟩ ⊗ |v_{−j'}⟩)(⟨v_j| ⊗ ⟨v_{j'}|)`. -/
def UcheckTilde (q : ℕ) [NeZero q] : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  ∑ j : ZMod q, ∑ j' : ZMod q,
    ketbra (tensorVec (fourierVec q (j + j')) (fourierVec q (-j')))
      (tensorVec (fourierVec q j) (fourierVec q j'))

/-- The **check-node unitary** `U^⊞ = (I ⊗ F†) SWAP Ũ^⊞` (PDF p. 3). It does not depend on the
channels. -/
def Ucheck (q : ℕ) [NeZero q] : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  ((1 : Matrix (ZMod q) (ZMod q) ℂ) ⊗ₖ (dftMat q)ᴴ) * swapMat q * UcheckTilde q

/-- The unitary `U₊` of PDF p. 4: `U₊(|v_j⟩ ⊗ |v_{j'}⟩) = |v_{j+j'}⟩ ⊗ |v_{j'}⟩`. -/
def Uplus (q : ℕ) [NeZero q] : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  ∑ j : ZMod q, ∑ j' : ZMod q,
    ketbra (tensorVec (fourierVec q (j + j')) (fourierVec q j'))
      (tensorVec (fourierVec q j) (fourierVec q j'))

/-- The unnormalized vector `|ζ̃_k⟩ = Σ_j √(λ^{(1)}_{k−j} λ^{(2)}_j) |v_j⟩` (PDF p. 4). -/
def zetaTilde {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (k : ZMod q) :
    EuclideanSpace ℂ (ZMod q) :=
  ∑ j : ZMod q, ((Real.sqrt (lam₁ (k - j) * lam₂ j) : ℝ) : ℂ) • fourierVec q j

/-- The normalized vector `|ζ_k⟩ = |ζ̃_k⟩ / ‖|ζ̃_k⟩‖` (PDF p. 4). When `ζ̃_k = 0` (exactly when
`λ^⊛_k = 0`) Lean's convention `0⁻¹ = 0` gives `ζ_k = 0`. -/
def zeta {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) (k : ZMod q) : EuclideanSpace ℂ (ZMod q) :=
  (((‖zetaTilde lam₁ lam₂ k‖)⁻¹ : ℝ) : ℂ) • zetaTilde lam₁ lam₂ k

/-- The Householder unitary of PDF p. 4 sending `|ζ⟩` to `|0⟩`:
`U = I` if `|ζ⟩ = |0⟩`, otherwise `U = I − 2|ζ'⟩⟨ζ'|` with `|ζ'⟩ = (|ζ⟩ − |0⟩)/‖|ζ⟩ − |0⟩‖`. -/
def householderToZero {q : ℕ} [NeZero q] (ζ : EuclideanSpace ℂ (ZMod q)) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  if ζ = ket0 q then 1
  else
    1 - (2 : ℂ) • ketbra ((((‖ζ - ket0 q‖)⁻¹ : ℝ) : ℂ) • (ζ - ket0 q))
      ((((‖ζ - ket0 q‖)⁻¹ : ℝ) : ℂ) • (ζ - ket0 q))

/-- The controlled unitary `U^{control}_{λ₁,λ₂} = Σ_k |v_k⟩⟨v_k| ⊗ U^k_{λ₁,λ₂}` with
`U^k_{λ₁,λ₂}` the Householder unitary taking `|ζ_k⟩` to `|0⟩` (PDF p. 4). -/
def Ucontrol {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) :
    Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  ∑ k : ZMod q, ketbra (fourierVec q k) (fourierVec q k) ⊗ₖ householderToZero (zeta lam₁ lam₂ k)

/-- The **bit-node unitary** `U^⊛_{λ₁,λ₂} = U^{control}_{λ₁,λ₂} U₊` (PDF p. 4). -/
def Ubit {q : ℕ} [NeZero q] (lam₁ lam₂ : ZMod q → ℝ) :
    Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  Ucontrol lam₁ lam₂ * Uplus q

end QaryBPQM


