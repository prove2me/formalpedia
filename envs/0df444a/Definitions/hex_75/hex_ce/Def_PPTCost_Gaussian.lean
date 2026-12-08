-- Prove2me | Definitions.hex_75.hex_ce.Def_PPTCost_Gaussian
-- name    : PPTCost_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:42:30.466063+00:00
-- url     : https://prove2.me/theorems/75cef62f-d295-594f-80ff-c020fd267969
-- title:
--   Gaussian states of finitely many bosonic modes, Fock-basis partial transpose, operator modulus and positive kernels
-- statement:
--   Consider finitely many bosonic modes, split into the modes $A$ of the first party and $B$ of the second. The Hilbert space is the Fock space $\ell^2(\mathbb N^{A\sqcup B})$ with occupation-number basis $|u\rangle$; an operator is described by its kernel $X_{uv}=\langle u|X|v\rangle$, and a state is a positive trace-class kernel of trace one.
--
--   * A state $\rho$ is **Gaussian** if for some $d\in\mathbb R^{2n}$ and real symmetric $\gamma$ its characteristic function is $\operatorname{tr}(\rho W(\xi))=\exp(-\tfrac14\xi^T\gamma\xi+i\xi\cdot d)$, $W(\xi)$ the Weyl operators; $\gamma$ is the covariance matrix of Ref. [15] (vacuum $\gamma=\mathbb 1$), $d$ the first moments. Mixed and displaced states are included.
--   * The **partial transpose** on $B$ is $\langle u_Au_B|X^\Gamma|v_Av_B\rangle=\langle u_Av_B|X|v_Au_B\rangle$.
--   * The **kernel** of a bounded operator $T$ is $\langle u|T|v\rangle$, and its **modulus** is $|T|=(T^*T)^{1/2}$.
--   * A kernel is **positive semidefinite** if every finite quadratic form $\sum_{u,v}\bar z_uX_{uv}z_v$ is real and nonnegative.
--
--   **Formalization Note** Gaussianity is the published `GaussianAt` (which also records finite energy and the moment identities, true for every Gaussian state). The partial transpose is taken in the Fock basis; another product basis changes it by a local unitary, which does not affect the positivity of the bi-negativity. The modulus is Mathlib's `CFC.abs` on the C*-algebra of bounded operators.
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Lemma 1 and its proof, p. 3 (PDF p. 3); Ref. [15], p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel GaussianAt)

noncomputable section

namespace PPTCost

attribute [local instance] Classical.decEq

/-!
# Bosonic Gaussian states, the Fock-basis partial transpose and kernels of bounded operators

Audenaert, Plenio, Eisert, arXiv:quant-ph/0207146v1, Lemma 1 and its proof (p. 3, PDF p. 3) and
Ref. [15] (p. 4, PDF p. 4).

A system of finitely many bosonic modes indexed by a finite type `I` has the Fock space
`ℓ²(ℕ^I)`; an operator is given by its kernel `X u v = ⟨u|X|v⟩` in the occupation-number basis
(the published `OscillatorKernel I`). States are the published `State (Occupation I)`
(positive trace-class kernels of trace one). Gaussianity is the published
`Support50.P14.GaussianAt ρ d γ`: the characteristic function is
`tr(ρ W(ξ)) = exp(−¼ ξᵀγξ + i ξ·d)` with the actual first moments `d` and the real symmetric
covariance matrix `γ` of Ref. [15] (interleaved quadratures `(x₁,p₁,…)`, vacuum `γ = 𝟙`).
-/

/-- A state of finitely many bosonic modes is **Gaussian** if it has a Gaussian characteristic
function for some mean vector and covariance matrix (any first moments, mixed or pure). -/
def IsGaussianState {I : Type} [Fintype I] (rho : State (Occupation I)) : Prop :=
  ∃ (d : QAlgorithms.Papers.Independent.Support50.P14.InterleavedQuadrature I → ℝ)
    (γ : QAlgorithms.Papers.Independent.Support50.P14.OscillatorCovariance I),
    GaussianAt rho.coefficients d γ

/-- The Fock space `ℓ²(ℕ^I)` of the modes `I`. -/
abbrev FockSpace (I : Type) := lp (fun _ : Occupation I => ℂ) 2

/-- The occupation-number basis vector `|u⟩` of the Fock space. -/
def fockBasis {I : Type} (u : Occupation I) : FockSpace I := lp.single 2 u (1 : ℂ)

/-- The kernel `⟨u|T|v⟩` of a bounded operator `T` on the Fock space. -/
def kernelOf {I : Type} (T : FockSpace I →L[ℂ] FockSpace I) : OscillatorKernel I :=
  fun u v => inner ℂ (fockBasis u) (T (fockBasis v))

/-- The modulus `|T| = (T* T)^{1/2}` of a bounded operator on a complex Hilbert space (Mathlib's
`CFC.abs`, the continuous-functional-calculus square root of `star T * T`). -/
def operatorAbs {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.abs T

/-- Partial transpose on the second party's modes `B` in the Fock basis:
`⟨u_A u_B|X^Γ|v_A v_B⟩ = ⟨u_A v_B|X|v_A u_B⟩`. -/
def fockPartialTransposeB {A B : Type} (X : OscillatorKernel (A ⊕ B)) : OscillatorKernel (A ⊕ B) :=
  fun u v => X (Sum.elim (u ∘ Sum.inl) (v ∘ Sum.inr)) (Sum.elim (v ∘ Sum.inl) (u ∘ Sum.inr))

/-- A kernel is positive semidefinite: every finite quadratic form `Σ_{u,v} z̄_u X_{uv} z_v` is a
nonnegative real number (the positivity clause of the published `IsDensity`). -/
def KernelPosSemidef {I : Type} (X : OscillatorKernel I) : Prop :=
  ∀ (s : Finset (Occupation I)) (z : Occupation I → ℂ),
    (∑ u ∈ s, ∑ v ∈ s, star (z u) * X u v * z v).im = 0 ∧
      0 ≤ (∑ u ∈ s, ∑ v ∈ s, star (z u) * X u v * z v).re

example {A B : Type} (X : OscillatorKernel (A ⊕ B)) :
    fockPartialTransposeB (fockPartialTransposeB X) = X := by
  funext u v
  simp only [fockPartialTransposeB]
  congr 1 <;> ext (a | b) <;> rfl

end PPTCost


