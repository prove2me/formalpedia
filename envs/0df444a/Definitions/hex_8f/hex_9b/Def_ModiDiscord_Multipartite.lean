-- Prove2me | Definitions.hex_8f.hex_9b.Def_ModiDiscord_Multipartite
-- name    : ModiDiscord_Multipartite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:36.582893+00:00
-- url     : https://prove2.me/theorems/8f9ba00b-f4e8-590f-9ec7-e15dbe6111b6
-- title:
--   $N$-partite marginals and their product, fully classical states (87), local broadcasting by local channels (Sec. V.A), relative entropy of discord $D_R$ to fully classical states
-- statement:
--   An $N$-partite state is a matrix indexed by $\prod_jX_j$ (party $j$ has the finite index type $X_j$).
--
--   * **Marginals** $\rho_{A_j}$ and their **product** $\pi_\rho=\rho_{A_1}\otimes\cdots\otimes\rho_{A_N}$ (Eq. (58)).
--   * **Fully classical state** (Eq. (87)): $\chi=\sum_zp_z\Pi_{z_1}\otimes\cdots\otimes\Pi_{z_N}$ for rank-one orthonormal bases $\{\Pi_a\}$ of every party and a probability distribution $p$.
--   * **Local broadcasting** (Sec. V.A): local channels $\Gamma_j:X_j\to X_j\otimes X_j'$ (finite normalized Kraus families) with $\mathrm{tr}_1\sigma=\mathrm{tr}_2\sigma=\rho$ for $\sigma=(\bigotimes_j\Gamma_j)(\rho)$.
--   * **Relative entropy of discord** $D_R(\rho)=\min_\chi S(\rho\|\chi)$ over fully classical $\chi$ (`EReal` infimum).
--
--   **Formalization Note** The page lets $\Gamma$ act on $\rho\otimes\omega$ with blank states $\omega_j$; a channel $X_j\to X_j\otimes X_j'$ is the same thing. $N$ is arbitrary here; the theorem using local broadcasting assumes $N\ge2$.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Eq. (58), p. 18; Eq. (87) and Sec. V.A, p. 29; p. 8 and Eq. (96), p. 32

import Definitions.hex_76.hex_1e.Def_ModiDiscord_Distance

open scoped ComplexConjugate Kronecker Matrix

namespace ModiDiscord

/-!
# N-partite states: marginals, fully classical states, local broadcasting

Modi et al., arXiv:1112.6238v3: total information, Eq. (58), p. 18; fully classical states,
Eq. (87), and local broadcasting, Sec. V.A, p. 29; relative entropy of discord `D_R` to fully
classical states, p. 8 and Eq. (96), p. 32.

An `N`-partite state is a matrix indexed by `(j : Fin N) → X j`, party `j` having the finite
index type `X j`.
-/

variable {N : ℕ} {X : Fin N → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]

/-- **Marginal of party `j`**, `ρ_{A_j} = tr_{all but j} ρ`: `(ρ_j)_{x x'} = Σ_z [z_j = x]
ρ_{z, z[j ↦ x']}`. -/
def marginal (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) (j : Fin N) :
    Matrix (X j) (X j) ℂ :=
  Matrix.of fun x x' => ∑ z : (i : Fin N) → X i,
    if z j = x then ρ z (Function.update z j x') else 0

/-- **Product of the marginals** `π_ρ = ρ_{A_1} ⊗ ⋯ ⊗ ρ_{A_N}` (Eq. (58), p. 18). -/
def prodMarginals (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) :
    Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ :=
  Matrix.of fun z z' => ∏ j, marginal ρ j (z j) (z' j)

/-- The product projector `Π_z = Π_{z_1} ⊗ ⋯ ⊗ Π_{z_N}` for orthonormal bases `e j` of the
parties (Eq. (87), p. 29). -/
noncomputable def prodProj (e : (j : Fin N) → OrthonormalBasis (X j) ℂ (EuclideanSpace ℂ (X j)))
    (z : (j : Fin N) → X j) : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ :=
  Matrix.of fun x x' => ∏ j, basisProj (e j) (z j) (x j) (x' j)

/-- **Fully classical state**, Eq. (87), p. 29: `χ = Σ_z p_z Π_z` for rank-one orthonormal bases
`{Π_a}` of every party and a probability distribution `p` on `z = (a, b, c, …)`. -/
def IsFullyClassical (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) : Prop :=
  ∃ (e : (j : Fin N) → OrthonormalBasis (X j) ℂ (EuclideanSpace ℂ (X j)))
    (p : ((j : Fin N) → X j) → ℝ),
    (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧ ρ = ∑ z, (p z : ℂ) • prodProj e z

/-- The Kraus operator `K_{1,k_1} ⊗ ⋯ ⊗ K_{N,k_N}` of a product of local channels
`Γ_j : X_j → X_j ⊗ X_j'` (copy `X_j'` of the same dimension), as a matrix from
`Π_j X_j` to `Π_j (X_j × X_j')`. -/
def prodKraus {m : Fin N → ℕ} (K : (j : Fin N) → Fin (m j) → Matrix (X j × X j) (X j) ℂ)
    (k : (j : Fin N) → Fin (m j)) :
    Matrix ((j : Fin N) → X j × X j) ((j : Fin N) → X j) ℂ :=
  Matrix.of fun y x => ∏ j, K j (k j) (y j) (x j)

/-- **Output of local channels** `σ = (Γ_1 ⊗ ⋯ ⊗ Γ_N)(ρ)`, each `Γ_j` given by the Kraus family
`K j`. -/
def localChannelOut {m : Fin N → ℕ}
    (K : (j : Fin N) → Fin (m j) → Matrix (X j × X j) (X j) ℂ)
    (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) :
    Matrix ((j : Fin N) → X j × X j) ((j : Fin N) → X j × X j) ℂ :=
  ∑ k : (j : Fin N) → Fin (m j), prodKraus K k * ρ * (prodKraus K k)ᴴ

/-- `tr_2 σ`: the reduction of `σ` on `Π_j (X_j × X_j')` to the first copies `Π_j X_j`. -/
def copyFirst (σ : Matrix ((j : Fin N) → X j × X j) ((j : Fin N) → X j × X j) ℂ) :
    Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ :=
  Matrix.of fun z z' => ∑ w : (j : Fin N) → X j, σ (fun j => (z j, w j)) (fun j => (z' j, w j))

/-- `tr_1 σ`: the reduction of `σ` to the second copies `Π_j X_j'`. -/
def copySecond (σ : Matrix ((j : Fin N) → X j × X j) ((j : Fin N) → X j × X j) ℂ) :
    Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ :=
  Matrix.of fun z z' => ∑ w : (j : Fin N) → X j, σ (fun j => (w j, z j)) (fun j => (w j, z' j))

/-- **Local broadcasting**, Sec. V.A, p. 29: there are local channels `Γ_j` (finite normalized
Kraus families, the published `QAlgorithms.IsKrausFamily`) such that `σ = (⊗_j Γ_j)(ρ)` has
`tr_1 σ = tr_2 σ = ρ`.

**Formalization Note** The page writes `Γ` acting on `ρ ⊗ ω` with blank states `ω_j`; a channel
`X_j → X_j ⊗ X_j'` is the same as a channel on `X_j ⊗ X_j'` applied to `· ⊗ ω_j`. -/
def IsLocallyBroadcastable (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) : Prop :=
  ∃ (m : Fin N → ℕ) (K : (j : Fin N) → Fin (m j) → Matrix (X j × X j) (X j) ℂ),
    (∀ j, QAlgorithms.IsKrausFamily (K j)) ∧
    copyFirst (localChannelOut K ρ) = ρ ∧ copySecond (localChannelOut K ρ) = ρ

/-- **Relative entropy of discord** to fully classical states, `D_R(ρ) = min_χ S(ρ‖χ)` over the
fully classical states `χ` of Eq. (87) (p. 8; Eq. (96), p. 32). Infimum in `EReal`. -/
noncomputable def relEntDiscordFC (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) :
    EReal :=
  ⨅ (χ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ) (_ : IsFullyClassical χ),
    WildeQIT.QMemory.qRelEntropy ρ χ

end ModiDiscord


