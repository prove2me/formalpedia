-- Prove2me | Definitions.hex_17.hex_be.Def_QCapStrongConverse_Pinching
-- name    : QCapStrongConverse_Pinching
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:43.053483+00:00
-- url     : https://prove2.me/theorems/17be8426-033a-5dff-96d4-acd15595650b
-- title:
--   Tensor powers of bipartite states, permutation invariance on $B^m$, eigenprojections and the pinching map
-- statement:
--   * $\omega^{\otimes m}_{RB}$ laid out on $R^mB^m=$ `(Fin m → R) × (Fin m → B)`.
--   * An operator on $B^m=$ `Fin m → B` is permutation invariant if it is unchanged under every permutation of the $m$ sites.
--   * The eigenprojection $\Pi_\lambda=1_{\{\lambda\}}(\sigma)$ and the pinching map $\mathcal P_\sigma(X)=\sum_{\lambda\in\mathrm{spec}\,\sigma}\Pi_\lambda X\Pi_\lambda$; $(\mathrm{id}_{R^m}\otimes\mathcal P_m)(X)$ and $\hat\omega_{R^mB^m}=(\mathrm{id}_{R^m}\otimes\mathcal P_m)(\omega^{\otimes m}_{RB})$ (C9).
--
--   **Formalization Note** The pinching sum is a `finsum` over the spectrum, which is finite for a matrix, so it is the paper's finite sum.
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Appendix C 2, Lemma 17 and Eq. (C9), p. 24

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QCapStrongConverse

/-!
# Tensor powers of states, permutation invariance and pinching

Cheng–Tomamichel, arXiv:2609.08998v1, Appendix C 2, Lemma 17 and Eq. (C9), p. 24.

* `ω^{⊗m}_{RB}` is laid out on `(Fin m → R) × (Fin m → B)` (all `R` copies, then all `B` copies),
  i.e. `R^m B^m`.
* A state on `B^m = Fin m → B` is permutation invariant if it is unchanged when the `m` sites are
  permuted.
* The pinching map of a Hermitian `σ` is `𝒫(X) = Σ_λ Π_λ X Π_λ`, the sum over the distinct
  eigenvalues `λ` of `σ` of its eigenprojections `Π_λ` (a finite sum: the spectrum of a matrix is
  finite).
-/

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- `ω^{⊗m}` of a bipartite operator, on `R^m B^m`. -/
def tensorPowState (ω : Matrix (R × B) (R × B) ℂ) (m : ℕ) :
    Matrix ((Fin m → R) × (Fin m → B)) ((Fin m → R) × (Fin m → B)) ℂ :=
  fun x y => ∏ i, ω (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- An operator on `B^m` is invariant under every permutation of the `m` sites. -/
def IsPermInvariant {m : ℕ} (σ : Matrix (Fin m → B) (Fin m → B) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin m), σ.submatrix (fun x => x ∘ π) (fun x => x ∘ π) = σ

/-- The eigenprojection `Π_λ = 1_{{λ}}(σ)` of a Hermitian `σ`. -/
def eigenProj {b : Type*} [Fintype b] [DecidableEq b] (σ : Matrix b b ℂ) (l : ℝ) :
    Matrix b b ℂ :=
  cfc (fun x : ℝ => if x = l then (1 : ℝ) else 0) σ

/-- The pinching map `𝒫_σ(X) = Σ_{λ ∈ spec σ} Π_λ X Π_λ`. -/
def pinching {b : Type*} [Fintype b] [DecidableEq b] (σ X : Matrix b b ℂ) : Matrix b b ℂ :=
  ∑ᶠ (l : ℝ) (_ : l ∈ spectrum ℝ σ), eigenProj σ l * X * eigenProj σ l

/-- `(id_{R^m} ⊗ 𝒫_σ)(X)` on `R^m B^m`. -/
def pinchingRight {m : ℕ} (σ : Matrix (Fin m → B) (Fin m → B) ℂ)
    (X : Matrix ((Fin m → R) × (Fin m → B)) ((Fin m → R) × (Fin m → B)) ℂ) :
    Matrix ((Fin m → R) × (Fin m → B)) ((Fin m → R) × (Fin m → B)) ℂ :=
  ∑ᶠ (l : ℝ) (_ : l ∈ spectrum ℝ σ),
    ((1 : Matrix (Fin m → R) (Fin m → R) ℂ) ⊗ₖ eigenProj σ l) * X *
      ((1 : Matrix (Fin m → R) (Fin m → R) ℂ) ⊗ₖ eigenProj σ l)

/-- `ω̂_{R^mB^m} = (id_{R^m} ⊗ 𝒫_m)(ω^{⊗m}_{RB})` (C9), `𝒫_m` the pinching of `σ^u`. -/
def pinchedPower {m : ℕ} (σu : Matrix (Fin m → B) (Fin m → B) ℂ) (ω : Matrix (R × B) (R × B) ℂ) :
    Matrix ((Fin m → R) × (Fin m → B)) ((Fin m → R) × (Fin m → B)) ℂ :=
  pinchingRight σu (tensorPowState ω m)

end QCapStrongConverse


