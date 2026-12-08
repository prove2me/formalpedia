-- Prove2me | Definitions.hex_99.hex_88.Def_LeungSmithContinuity_Channels
-- name    : LeungSmithContinuity_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:13.064422+00:00
-- url     : https://prove2.me/theorems/9988368e-59ef-5645-925d-3f8f7c22f2fb
-- title:
--   Tensor powers $\mathcal N^{\otimes n}$, $I\otimes\mathcal N^{\otimes n}$ and the complementary channel $\hat{\mathcal N}^{\otimes n}$ of a finite-dimensional channel
-- statement:
--   Let $\mathcal N:A'\to B$ be a quantum channel with Kraus operators $\{K_i\}_{i\in\iota}$, $\mathcal N(X)=\sum_i K_iXK_i^\dagger$, $\sum_iK_i^\dagger K_i=I$. The $n$-fold system $A'^{\otimes n}$ has the product basis indexed by $(a_1,\dots,a_n)$.
--
--   1. The **tensor power** $\mathcal N^{\otimes n}$ acts on operators of $A'^{\otimes n}$ by $\mathcal N^{\otimes n}(X)=\sum_{k}K_kXK_k^\dagger$ with $K_k=K_{k_1}\otimes\cdots\otimes K_{k_n}$, $k\in\iota^n$. For $n=0$ it is the identity of the one-dimensional system.
--   2. For a finite reference system $R$, $(I_R\otimes\mathcal N^{\otimes n})(X)=\sum_k(I_R\otimes K_k)X(I_R\otimes K_k)^\dagger$ on operators of $R\otimes A'^{\otimes n}$.
--   3. With the isometric extension $U=\sum_iK_i\otimes|i\rangle_E$ (environment $E$ with basis indexed by $\iota$), the **complementary channel** of $\mathcal N^{\otimes n}$ is $\hat{\mathcal N}^{\otimes n}(X)=\mathrm{Tr}_{B^n}U^{\otimes n}X(U^{\otimes n})^\dagger$, i.e. $\hat{\mathcal N}^{\otimes n}(X)_{k,l}=\mathrm{Tr}(K_kXK_l^\dagger)$.
--
--   These are the shorthands $\mathcal N^n$, $A'^n$, $E^n$ of Sec. II.C and the map $\hat{\mathcal N}(\rho)=\mathrm{Tr}_BU\rho U^\dagger$ of Definition 7.
--
--   **Formalization Note.** Channels are the published Kraus-form `WildeQIT.QChannel`; systems are finite types, $A'^{\otimes n}$ is `Fin n → A'`, $R\otimes A'^{\otimes n}$ is `R × (Fin n → A')` (reference first, Kronecker convention).
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Sec. II.A and II.C, pp. 2, 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
# Tensor powers and complementary channels of a finite-dimensional channel

Leung, Smith, *Continuity of quantum channel capacities*, arXiv:0810.4931v2, Sec. II.A (p. 2) and
Sec. II.C (p. 4): "We will use shorthands `N^n`, `A'^n`, `B^n`, and `E^n` to stand for `N^{⊗n}`,
`A'^{⊗n}`, `B^{⊗n}`, and `E^{⊗n}`"; "`N̂(ρ) = Tr_B UρU†`, with `U : H_{A'} → H_B ⊗ H_E` an isometric
extension of `N`"; `I ⊗ N^n` acts on `B(A A'^n)`.

Channels are the published Kraus-form channels `WildeQIT.QChannel A' B` (finite Kraus family
`K i : Matrix B A' ℂ` with `∑ᵢ Kᵢ† Kᵢ = I`), acting by `N(X) = ∑ᵢ Kᵢ X Kᵢ†`. The `n`-fold system
`A'^{⊗n}` is indexed by `Fin n → A'` (tensor product of the standard bases).
-/

open Matrix
open scoped Kronecker

namespace LeungSmithContinuity

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- The Kraus operators of `N^{⊗n}`: for `k : Fin n → ι`, the tensor product
`K_{k 0} ⊗ ⋯ ⊗ K_{k (n-1)} : A'^{⊗n} → B^{⊗n}`, with entries `∏ⱼ (K_{k j})_{y j, x j}`. -/
def powKraus (N : WildeQIT.QChannel A' B) (n : ℕ) (k : Fin n → N.ι) :
    Matrix (Fin n → B) (Fin n → A') ℂ :=
  Matrix.of fun y x => ∏ j, N.K (k j) (y j) (x j)

/-- The tensor power `N^{⊗n}` applied to an operator on `A'^{⊗n}`:
`N^{⊗n}(X) = ∑_k (⊗ⱼ K_{k j}) X (⊗ⱼ K_{k j})†`. For `n = 0` it is the identity of the
one-dimensional system `Fin 0 → A'`. -/
def tensorPowApply (N : WildeQIT.QChannel A' B) (n : ℕ)
    (X : Matrix (Fin n → A') (Fin n → A') ℂ) : Matrix (Fin n → B) (Fin n → B) ℂ :=
  ∑ k : Fin n → N.ι, powKraus N n k * X * (powKraus N n k)ᴴ

/-- `(I_R ⊗ N^{⊗n})(X)` for an operator `X` on `R ⊗ A'^{⊗n}` (reference system first). -/
def refTensorPowApply (N : WildeQIT.QChannel A' B) (n : ℕ) (R : Type) [Fintype R]
    [DecidableEq R] (X : Matrix (R × (Fin n → A')) (R × (Fin n → A')) ℂ) :
    Matrix (R × (Fin n → B)) (R × (Fin n → B)) ℂ :=
  ∑ k : Fin n → N.ι, ((1 : Matrix R R ℂ) ⊗ₖ powKraus N n k) * X *
    ((1 : Matrix R R ℂ) ⊗ₖ powKraus N n k)ᴴ

/-- The complementary channel of `N^{⊗n}`, `N̂^{⊗n}(X) = Tr_{B^n} U^{⊗n} X (U^{⊗n})†`, for the
isometric extension `U = ∑ᵢ Kᵢ ⊗ |i⟩_E` built from the Kraus operators (environment `E` indexed by
`N.ι`, so `E^n` is indexed by `Fin n → N.ι`): `N̂^{⊗n}(X)_{k,l} = Tr(K_k X K_l†)`. -/
def complTensorPowApply (N : WildeQIT.QChannel A' B) (n : ℕ)
    (X : Matrix (Fin n → A') (Fin n → A') ℂ) : Matrix (Fin n → N.ι) (Fin n → N.ι) ℂ :=
  Matrix.of fun k l => (powKraus N n k * X * (powKraus N n l)ᴴ).trace

end LeungSmithContinuity


