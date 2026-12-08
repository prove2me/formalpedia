-- Prove2me | Definitions.hex_5c.hex_ba.Def_QCMIRecon_TensorPower
-- name    : QCMIRecon_TensorPower
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:12.481583+00:00
-- url     : https://prove2.me/theorems/5cba3df0-07d4-5d24-8883-4e08627cb0cd
-- title:
--   Tensor powers $\rho^{\otimes n}$, $\mathcal E^{\otimes n}$, permutation operators $P_X(\pi)$ and permutation-invariant channels (Eq. (36))
-- statement:
--   For an operator $M$ on $X$, $M^{\otimes n}$ acts on $X^{\otimes n}$ with matrix entries $\prod_i M_{x_iy_i}$. The **permutation operator** $P_X(\pi)$, $\pi\in S_n$, is $P_X(\pi)|a_1,\dots,a_n\rangle=|a_{\pi^{-1}(1)},\dots,a_{\pi^{-1}(n)}\rangle$, and $P_{BC}(\pi)=P_B(\pi)\otimes P_C(\pi)$ on $B^nC^n$. For a linear map $\mathcal E:B\to BC$, $\mathcal E^{\otimes n}:B^n\to B^nC^n$ is the linear extension of $|b\rangle\langle b'|\mapsto\bigotimes_i\mathcal E(|b_i\rangle\langle b'_i|)$.
--
--   For $\Lambda:B^n\to B^nC^n$ define
--
--   $$
--   \tilde\Lambda(\omega):=\frac1{n!}\sum_{\pi\in S_n}P_{BC}(\pi)\,\Lambda\big(P_B(\pi)^\dagger\omega P_B(\pi)\big)\,P_{BC}(\pi)^\dagger .
--   $$
--
--   $\Lambda$ is **permutation-invariant** ($\Lambda\in\mathrm{Sym}$) if $\Lambda=\tilde\Lambda$.
--
--   **Formalization Note** $X^{\otimes n}$ has the basis `Fin n → X`; $M^{\otimes n}$ is the published `ShadowTomography.UpperBound.tensorPow` and $P_X(\pi)$ the published `OptimalSpectrum.Entangled.permOp` (same orientation $\pi^{-1}$ as the page). $B^nC^n$ is indexed by `(Fin n → B) × (Fin n → C)`. `regroup2` and `regroup3` are the canonical equivalences $(XY)^n\cong X^nY^n$ and $(BCR)^n\cong B^nC^nR^n$.
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Eq. (36), p. 6; Lemmas 7–8, pp. 4–5

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_88.hex_7a.Def_OptimalSpectrum_Entangled_permOp

open Matrix

namespace QCMIRecon

/-!
# `n` copies: tensor powers, regrouping, permutation operators, permutation-invariant channels

arXiv:1411.4921v4, p. 2 (`ρ^{⊗n}`, `Λ_n : B^n → B^nC^n`), p. 4 (Lemma 7: `[ρ, P_XY(π)] = 0`), p. 5
(Lemma 8: `E^{⊗n}`) and p. 6, Eq. (36):

  `Λ̃(ω) := (1/n!) Σ_{π ∈ S_n} P_BC(π) Λ(P_B(π)† ω P_B(π)) P_BC(π)†`,

"with `P_X(π)` a representation of a permutation `π` from `S_n` in `X^{⊗n}` such that
`P_X(π)|a_1,…,a_n⟩ = |a_{π^{-1}(1)},…,a_{π^{-1}(n)}⟩`. Let Sym be the set of all
permutation-invariant quantum operations, i.e. all `Λ` such that `Λ = Λ̃`."

* `X^{⊗n}` has the basis `Fin n → X`; `M^{⊗n}` is the published
  `ShadowTomography.UpperBound.tensorPow M n`, with entries `∏_i M_{x_i y_i}`.
* `B^n C^n` is indexed by `(Fin n → B) × (Fin n → C)`; `regroup2` is the canonical
  `(Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y)` (from `(XY)^{⊗n}` to `X^n Y^n`) and `regroup3` the
  analogous `(Fin n → (B × C) × R) ≃ ((Fin n → B) × (Fin n → C)) × (Fin n → R)`.
* `P_X(π)` is the published `OptimalSpectrum.Entangled.permOp π`: `⟨x|P_X(π)|y⟩ = [x = y ∘ π⁻¹]`,
  i.e. `P_X(π)|a_1,…,a_n⟩ = |a_{π⁻¹(1)},…,a_{π⁻¹(n)}⟩`, the page's orientation.
* `permOpBC π = P_B(π) ⊗ P_C(π)` is `P_BC(π)` on `B^n C^n`.
* `chanTensorPow n E` is `E^{⊗n}` for a linear map `E : B → BC`, the linear extension of
  `|b⟩⟨b'| ↦ ⊗_i E(|b_i⟩⟨b'_i|)`, with output regrouped as `B^n C^n`.
* `IsPermInvariantChannel Λ` is `Λ = Λ̃` (Eq. (36)).
-/

/-- Regrouping `(XY)^n ≃ X^n Y^n`: `(Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y)`. -/
def regroup2 (n : ℕ) (X Y : Type) : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun g := fun i => (g.1 i, g.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regrouping `(BCR)^n ≃ B^n C^n R^n`:
`(Fin n → (B × C) × R) ≃ ((Fin n → B) × (Fin n → C)) × (Fin n → R)`. -/
def regroup3 (n : ℕ) (B C R : Type) :
    (Fin n → (B × C) × R) ≃ ((Fin n → B) × (Fin n → C)) × (Fin n → R) where
  toFun f := ((fun i => (f i).1.1, fun i => (f i).1.2), fun i => (f i).2)
  invFun g := fun i => ((g.1.1 i, g.1.2 i), g.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `P_BC(π) = P_B(π) ⊗ P_C(π)` on `B^n C^n`, indexed by `(Fin n → B) × (Fin n → C)`. -/
def permOpBC {B C : Type} [DecidableEq B] [DecidableEq C] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix ((Fin n → B) × (Fin n → C)) ((Fin n → B) × (Fin n → C)) ℂ :=
  Matrix.of fun p q =>
    (OptimalSpectrum.Entangled.permOp π : Matrix (Fin n → B) (Fin n → B) ℂ) p.1 q.1 *
    (OptimalSpectrum.Entangled.permOp π : Matrix (Fin n → C) (Fin n → C) ℂ) p.2 q.2

/-- `E^{⊗n} : B^n → B^n C^n` for a linear map `E : B → BC`: the linear extension of
`|b⟩⟨b'| ↦ ⊗_i E(|b_i⟩⟨b'_i|)`, output indexed by `(Fin n → B) × (Fin n → C)`. -/
def chanTensorPow {B C : Type} [DecidableEq B] [Fintype B] (n : ℕ)
    (E : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ) (X : Matrix (Fin n → B) (Fin n → B) ℂ) :
    Matrix ((Fin n → B) × (Fin n → C)) ((Fin n → B) × (Fin n → C)) ℂ :=
  Matrix.of fun p q => ∑ b : Fin n → B, ∑ b' : Fin n → B,
    X b b' * ∏ i, E (Matrix.single (b i) (b' i) (1 : ℂ)) (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- `Λ : B^n → B^n C^n` is permutation-invariant (`Λ ∈ Sym`) if `Λ = Λ̃`, Eq. (36):
`Λ(ω) = (1/n!) Σ_π P_BC(π) Λ(P_B(π)† ω P_B(π)) P_BC(π)†` for every `ω`. -/
def IsPermInvariantChannel {B C : Type} [DecidableEq B] [DecidableEq C] [Fintype B] [Fintype C]
    {n : ℕ}
    (Λ : Matrix (Fin n → B) (Fin n → B) ℂ →ₗ[ℂ]
      Matrix ((Fin n → B) × (Fin n → C)) ((Fin n → B) × (Fin n → C)) ℂ) : Prop :=
  ∀ ω : Matrix (Fin n → B) (Fin n → B) ℂ,
    Λ ω = ((Nat.factorial n : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin n),
      permOpBC π *
        Λ ((OptimalSpectrum.Entangled.permOp π)ᴴ * ω * OptimalSpectrum.Entangled.permOp π) *
        (permOpBC π)ᴴ

end QCMIRecon


