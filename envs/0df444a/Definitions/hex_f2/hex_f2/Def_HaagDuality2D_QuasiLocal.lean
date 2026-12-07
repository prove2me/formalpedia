-- Prove2me | Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
-- name    : HaagDuality2D_QuasiLocal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:07.400712+00:00
-- url     : https://prove2.me/theorems/f2f2dd6e-8f97-5f32-8c52-40a3de1ac726
-- title:
--   Quantum spin systems on $\mathbb Z^2$: local algebras, states, GNS, Haag duality, interactions, Assumption 2.2.1
-- statement:
--   Each site carries $\mathbb C^d$ with basis $\iota$ ($d=|\iota|$); for finite $S\subset\mathbb Z^2$ the local algebra is $\mathcal A_S=\bigotimes_{x\in S}M_d=\operatorname{End}\bigotimes_{x\in S}\mathbb C^d$, with the embeddings $X\mapsto X\otimes1$. The quasi-local algebra $\mathcal A_\Gamma$ is the norm closure of $\bigcup_{S\subset\Gamma}\mathcal A_S$ (Section 1). A representation $\pi$ of $\mathcal A$ on a Hilbert space $\mathcal H$ is recorded by its restrictions to the local algebras (compatible unital $*$-homomorphisms), a state by its compatible positive normalized restrictions. A state is **pure** if it is not a non-trivial convex combination of states; $(\mathcal H,\pi,\Omega)$ is a **GNS triple** of $\omega$ if $\omega(X)=\langle\Omega,\pi(X)\Omega\rangle$ and $\pi(\mathcal A)\Omega$ is dense (Eq. (1)).
--
--   For $\Gamma\subset\mathbb Z^2$, $\pi(\mathcal A_\Gamma)'$ and $\pi(\mathcal A_\Gamma)''$ are the commutant and bicommutant in $B(\mathcal H)$ of $\bigcup_{S\subset\Gamma\text{ finite}}\pi(\mathcal A_S)$. **Haag duality**: $\pi(\mathcal A_{\Lambda^c})'=\pi(\mathcal A_\Lambda)''$ for every cone $\Lambda$. **Approximate Haag duality** (Section 1, Eqs. (2)–(4)): for every $\varphi\in(0,2\pi)$ and $\varepsilon>0$ with $\varphi+4\varepsilon<2\pi$ there are $R_{\varphi,\varepsilon}>0$ and non-increasing $f_{\varphi,\varepsilon,\delta}$ on $[0,\infty)$ tending to $0$ such that for every cone $\Lambda$ of opening angle $\varphi$ there is a unitary $U_{\Lambda,\varepsilon}$ with $\pi(\mathcal A_{\Lambda^c})'\subset\operatorname{Ad}(U_{\Lambda,\varepsilon})(\pi(\mathcal A_{(\Lambda-R e_\Lambda)_\varepsilon})'')$ and, for all $\delta>0$, $t\ge0$, a unitary $\tilde U\in\pi(\mathcal A_{\Lambda_{\varepsilon+\delta}-te_\Lambda})''$ with $\|U_{\Lambda,\varepsilon}-\tilde U\|\le f_{\varphi,\varepsilon,\delta}(t)$. **Coarse Haag duality**: Haag duality for the cones of the coarse-grained lattice.
--
--   An **interaction** assigns $\Phi(X)\in\mathcal A_X$ to each finite $X$; $H_\Phi(\Lambda)=\sum_{X\subset\Lambda}\Phi(X)$ (Eq. (7)) and $Q_\Lambda$ is the spectral projection of $H_\Phi(\Lambda)$ at $0$. A state is frustration free if $\omega(\Phi(X))=0$ for all $X$. **Setting 2.1.2**: $\omega_0$ pure with GNS triple $(\mathcal H,\pi,\Omega)$, $\Phi$ uniformly bounded and of finite range, $\Phi(X)\ge0$ and $\omega_0(\Phi(X))=0$. $K_\Gamma=\bigcap_{X\subset\Gamma}\ker\pi(\Phi(X))$ and $P_\Gamma$ is the orthogonal projection onto it (Eq. (8)). **Assumption 2.2.1** for $\Gamma$ (with $\Gamma^{(R)}_N=\Gamma\cap\Lambda_N$, $\Gamma^{(L)}_N=\Gamma^c\cap\Lambda_N$): unit vectors $\Omega_N\in Q_{\Lambda_N}\mathcal H_N\subset Q_{\Gamma^{(L)}_N}\mathcal H^{(L)}_N\otimes Q_{\Gamma^{(R)}_N}\mathcal H^{(R)}_N$; $\omega_0$ is the unique frustration-free state; $\mathbb R$-linear maps $S^{(1)}_\ell$, $S^{(2)}_\ell$ and linear maps $\Theta_\ell$; and a bounded $f\ge0$ with $\lim_s\limsup_t f(t,s)=0$ satisfying the estimates (30)–(32).
--
--   These are the operator-algebraic notions in which the paper's main results are stated.
--
--   **Formalization Note** The quasi-local algebra is not built as a C\*-inductive limit: states and representations are compatible families on the local algebras, which is equivalent, and bicommutants are unchanged by norm closure. Representations are unital. $Q_\Lambda$ is the orthogonal projection onto $\ker H_\Phi(\Lambda)$ (equal to the spectral projection at $0$ of the positive $H_\Phi(\Lambda)$); $P_\Gamma$ is the projection onto the closure of $K_\Gamma$, which is closed. In Assumption 2.2.1 the estimates (30)–(32) are required for $N\ge3\ell$, where every operator in them is supported in $\Lambda_N$ (only $N\to\infty$ enters), and $\|S^{(i)}_\ell\|$ is replaced by a bound $C_i(\ell)\ge0$ with $\|S^{(i)}_\ell(A)\|\le C_i(\ell)\|A\|$, an equivalent formulation. Matrix norms are operator norms. "Decreasing" in approximate Haag duality is read as non-increasing.
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 3-8, Section 1 (quasi-local algebra, states, GNS, Haag duality, approximate Haag duality), Setting 2.1.2, Eqs. (7)–(8), Assumption 2.2.1

import Mathlib
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice

noncomputable section

open scoped ComplexOrder Matrix InnerProductSpace Topology
open Filter

namespace HaagDuality2D

/-! # Quantum spin systems on `ℤ²` (arXiv:2509.23734v2, Sections 1 and 2)

The site Hilbert space is `ℂ^ι` (`d = card ι`); the local algebra of a finite region `S` is
`A_S = End (⊗_{x ∈ S} ℂ^ι)`, realised as matrices indexed by configurations `S → ι`.
The quasi-local algebra `A_Γ` is the norm closure of `⋃_{S ⊂ Γ finite} A_S`; a representation
of `A` is therefore the same thing as a compatible family of unital ∗-representations of the
local algebras (`QLRep`), a state is a compatible family of local states (`QLState`), and
`π(A_Γ)''` is the bicommutant of `⋃_{S ⊂ Γ finite} π(A_S)` (a bicommutant does not change
under norm closure).
-/

attribute [local instance] Classical.propDecidable

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The local algebra `A_S = ⊗_{x ∈ S} M_d ≅ End(⊗_{x∈S} ℂ^ι)` of a finite set of sites. -/
abbrev LocalAlg (S : Finset Site) := Matrix (S → ι) (S → ι) ℂ

variable {ι}

/-- The embedding `A_S ↪ A_T` (`S ⊆ T`), `X ↦ X ⊗ 1_{T \ S}`. -/
def embed {S T : Finset Site} (h : S ⊆ T) (X : LocalAlg ι S) : LocalAlg ι T :=
  fun σ τ => X (fun x => σ ⟨x.1, h x.2⟩) (fun x => τ ⟨x.1, h x.2⟩) *
    if ∀ y : T, y.1 ∉ S → σ y = τ y then 1 else 0

/-- `X ⊗ 1_{T \ S}` if `S ⊆ T`, and `0` otherwise (a total version of `embed`). -/
def ext (T : Finset Site) {S : Finset Site} (X : LocalAlg ι S) : LocalAlg ι T :=
  if h : S ⊆ T then embed h X else 0

variable (ι)

/-- A (unital) representation `π` of the quasi-local algebra `A` on a Hilbert space `ℋ`,
given by its restrictions to the local algebras. -/
structure QLRep (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  /-- the restriction of `π` to `A_S` -/
  rep : (S : Finset Site) → LocalAlg ι S →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)
  /-- compatibility with the embeddings `A_S ↪ A_T` -/
  compat : ∀ (S T : Finset Site) (h : S ⊆ T) (X : LocalAlg ι S), rep T (embed h X) = rep S X

/-- A state on the quasi-local algebra `A`, given by its (positive, normalised, compatible)
restrictions to the local algebras. -/
structure QLState where
  /-- the restriction of the state to `A_S` -/
  val : (S : Finset Site) → LocalAlg ι S →ₗ[ℂ] ℂ
  pos : ∀ (S : Finset Site) (X : LocalAlg ι S), 0 ≤ val S (Xᴴ * X)
  unital : ∀ S : Finset Site, val S 1 = 1
  compat : ∀ (S T : Finset Site) (h : S ⊆ T) (X : LocalAlg ι S), val T (embed h X) = val S X

variable {ι}

/-- Section 1: a pure state cannot be written as a non-trivial convex combination of states. -/
def QLState.IsPure (ω : QLState ι) : Prop :=
  ∀ (ω₁ ω₂ : QLState ι) (t : ℝ), 0 < t → t < 1 →
    (∀ S X, ω.val S X = (t : ℂ) * ω₁.val S X + ((1 - t : ℝ) : ℂ) * ω₂.val S X) →
      ∀ S X, ω₁.val S X = ω.val S X ∧ ω₂.val S X = ω.val S X

section Rep

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Section 1: `(ℋ, π, Ω)` is a GNS triple of `ω`: `ω(A) = ⟨Ω, π(A) Ω⟩` (inner product linear
in the second variable) and `π(A)Ω` is dense in `ℋ`, Eq. (1). -/
def IsGNS (ω : QLState ι) (π : QLRep ι ℋ) (Ω : ℋ) : Prop :=
  (∀ (S : Finset Site) (X : LocalAlg ι S), ω.val S X = ⟪Ω, π.rep S X Ω⟫_ℂ) ∧
    Dense {v : ℋ | ∃ (S : Finset Site) (X : LocalAlg ι S), v = π.rep S X Ω}

/-- `π(A_{Γ,loc})`: the images of the local algebras of the finite subsets of `Γ ⊆ ℤ²`. -/
def localImage (π : QLRep ι ℋ) (Γ : Set Site) : Set (ℋ →L[ℂ] ℋ) :=
  {T | ∃ (S : Finset Site) (_ : (S : Set Site) ⊆ Γ) (X : LocalAlg ι S), T = π.rep S X}

/-- The commutant `π(A_Γ)'`. -/
def commutant (π : QLRep ι ℋ) (Γ : Set Site) : Set (ℋ →L[ℂ] ℋ) :=
  Set.centralizer (localImage π Γ)

/-- The von Neumann algebra `π(A_Γ)''`. -/
def vN (π : QLRep ι ℋ) (Γ : Set Site) : Set (ℋ →L[ℂ] ℋ) :=
  Set.centralizer (Set.centralizer (localImage π Γ))

/-- Section 1, Definition (Haag duality): `π(A_{Λᶜ})' = π(A_Λ)''` for every cone `Λ ⊂ ℝ²`. -/
def HaagDuality (π : QLRep ι ℋ) : Prop :=
  ∀ C : Set (ℝ × ℝ), IsCone C → commutant π (latticePts Cᶜ) = vN π (latticePts C)

/-- Section 1, Definition (approximate Haag duality), Eqs. (2)–(4). Cones of opening angle
`|arg Λ| = φ` are the `Λ_{a,θ,φ/2}`; `(Λ - R e_Λ)_ε = Λ_{a - R e_Λ, θ, φ/2 + ε}` and
`Λ_{ε+δ} - t e_Λ = Λ_{a - t e_Λ, θ, φ/2 + ε + δ}`; "decreasing" is read as non-increasing. -/
def ApproxHaagDuality (π : QLRep ι ℋ) : Prop :=
  ∀ φ ε : ℝ, 0 < φ → φ < 2 * Real.pi → 0 < ε → φ + 4 * ε < 2 * Real.pi →
    ∃ R : ℝ, 0 < R ∧ ∃ f : ℝ → ℝ → ℝ,
      (∀ δ : ℝ, 0 < δ → AntitoneOn (f δ) (Set.Ici 0) ∧ Tendsto (f δ) atTop (𝓝 0)) ∧
      ∀ (a : ℝ × ℝ) (θ : ℝ), ∃ U ∈ unitary (ℋ →L[ℂ] ℋ),
        commutant π (latticePts (cone a θ (φ / 2))ᶜ) ⊆
          (fun T => U * T * star U) '' vN π (latticePts (cone (a - R • coneDir θ) θ (φ / 2 + ε))) ∧
        ∀ δ : ℝ, 0 < δ → ∀ t : ℝ, 0 ≤ t →
          ∃ V ∈ unitary (ℋ →L[ℂ] ℋ),
            V ∈ vN π (latticePts (cone (a - t • coneDir θ) θ (φ / 2 + ε + δ))) ∧ ‖U - V‖ ≤ f δ t

/-- Corollary 4.1.6: Haag duality for the coarse-grained lattice whose sites are the blocks
`{2i, 2i+1} × {2j, 2j+1}`: for every cone `Λ` of the coarse lattice,
`π(A^{coarse}_{Λᶜ})' = π(A^{coarse}_Λ)''`. -/
def CoarseHaagDuality (π : QLRep ι ℋ) : Prop :=
  ∀ C : Set (ℝ × ℝ), IsCone C → commutant π (coarseLatticePts Cᶜ) = vN π (coarseLatticePts C)

end Rep

/-! ## Interactions (Section 2) -/

variable (ι) in
/-- An interaction: an element `Φ(X) ∈ A_X` for each finite `X ⊂ ℤ²`. -/
abbrev Interaction := (X : Finset Site) → LocalAlg ι X

/-- `ω` is frustration free for `Φ`: `ω(Φ(X)) = 0` for every finite `X`. -/
def QLState.IsFrustrationFree (ω : QLState ι) (Φ : Interaction ι) : Prop :=
  ∀ X : Finset Site, ω.val X (Φ X) = 0

/-- `Φ` has finite range: `Φ(X) = 0` when the diameter of `X` exceeds some `r`. -/
def Interaction.FiniteRange (Φ : Interaction ι) : Prop :=
  ∃ r : ℕ, ∀ X : Finset Site, (∃ x ∈ X, ∃ y ∈ X, (r : ℤ) < l1dist x y) → Φ X = 0

open scoped Matrix.Norms.L2Operator in
/-- `Φ` is uniformly bounded: `sup_X ‖Φ(X)‖ < ∞` (operator norm). -/
def Interaction.UniformlyBounded (Φ : Interaction ι) : Prop :=
  ∃ C : ℝ, ∀ X : Finset Site, ‖Φ X‖ ≤ C

/-- Eq. (7): `H_Φ(Λ) = Σ_{X ⊂ Λ} Φ(X)`. -/
def Interaction.ham (Φ : Interaction ι) (Λ : Finset Site) : LocalAlg ι Λ :=
  Λ.powerset.attach.sum fun X => embed (Finset.mem_powerset.mp X.2) (Φ X.1)

/-- The orthogonal projection onto the kernel of a matrix. -/
def kerProj {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.toEuclideanLin.symm
    ((LinearMap.ker (Matrix.toEuclideanLin M)).starProjection :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n)

/-- Section 2: `Q_Λ`, the spectral projection of `H_Φ(Λ) ≥ 0` corresponding to `0`, i.e. the
orthogonal projection onto `ker H_Φ(Λ)`. -/
def Interaction.Qspec (Φ : Interaction ι) (Λ : Finset Site) : LocalAlg ι Λ :=
  kerProj (Φ.ham Λ)

section Setting

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Setting 2.1.2: `ω₀` is a pure state with GNS triple `(ℋ, π, Ω)`, and `Φ` is a uniformly
bounded finite range interaction with `Φ(X) ≥ 0` (Eq. (5)) and `ω₀(Φ(X)) = 0` (Eq. (6)). -/
def Setting212 (ω₀ : QLState ι) (π : QLRep ι ℋ) (Ω : ℋ) (Φ : Interaction ι) : Prop :=
  ω₀.IsPure ∧ IsGNS ω₀ π Ω ∧ Φ.UniformlyBounded ∧ Φ.FiniteRange ∧
    (∀ X : Finset Site, (Φ X).PosSemidef) ∧ ω₀.IsFrustrationFree Φ

/-- Eq. (8): `K_Γ = ⋂_{X ⊂ Γ} ker π(Φ(X))` (`X` finite). -/
def kerSpace (π : QLRep ι ℋ) (Φ : Interaction ι) (Γ : Set Site) : Submodule ℂ ℋ :=
  ⨅ X : {X : Finset Site // (X : Set Site) ⊆ Γ},
    LinearMap.ker ((π.rep X.1 (Φ X.1) : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ)

/-- Lemma 2.1.3: `P_Γ`, the orthogonal projection onto `K_Γ` (a closed subspace; it is written
as its closure so that the projection is defined without a proof of closedness). -/
def projP (π : QLRep ι ℋ) (Φ : Interaction ι) (Γ : Set Site) : ℋ →L[ℂ] ℋ :=
  (kerSpace π Φ Γ).topologicalClosure.starProjection

end Setting

/-! ## Assumption 2.2.1 -/

/-- `Γ ⊂ ℤ²` is connected for the nearest-neighbour graph. -/
def IsLatticeConnected (Γ : Set Site) : Prop :=
  ∀ x ∈ Γ, ∀ y ∈ Γ, Relation.ReflTransGen (fun p q => p ∈ Γ ∧ q ∈ Γ ∧ l1dist p q = 1) x y

/-- `Γ^{(R)}_N = Γ ∩ Λ_N`. -/
def ΓR (Γ : Set Site) (N : ℕ) : Finset Site := (box N).filter (· ∈ Γ)

/-- `Γ^{(L)}_N = Γᶜ ∩ Λ_N`. -/
def ΓL (Γ : Set Site) (N : ℕ) : Finset Site := (box N).filter (· ∉ Γ)

open scoped Matrix.Norms.L2Operator in
/-- Assumption 2.2.1 for `Γ`, with `Λ_N = [-N, N]² ∩ ℤ²`, `H_N = ℂ^{(ι^{Λ_N})}`. Operators on
subregions act on `H_N` tensored with the identity (`ext`). The inequalities (30)–(32) are
required for `N ≥ 3ℓ`, where every operator in them is supported in `Λ_N` (only their limit
`N → ∞` enters). The operator norms `‖S^{(i)}_ℓ‖` are replaced by bounds `C_i(ℓ)` with
`‖S^{(i)}_ℓ(A)‖ ≤ C_i(ℓ)‖A‖`; this is equivalent, since `C_i(ℓ) = ‖S^{(i)}_ℓ‖` is allowed and any
admissible `C_i(ℓ) ≥ ‖S^{(i)}_ℓ‖`. -/
def Assumption221 (ω₀ : QLState ι) (Φ : Interaction ι) (Γ : Set Site) : Prop :=
  ∃ Ωv : (N : ℕ) → EuclideanSpace ℂ (box N → ι),
    -- (1)
    (∀ N : ℕ, ‖Ωv N‖ = 1 ∧ Matrix.toEuclideanLin (Φ.Qspec (box N)) (Ωv N) = Ωv N ∧
      ext (box N) (Φ.Qspec (ΓL Γ N)) * ext (box N) (Φ.Qspec (ΓR Γ N)) * Φ.Qspec (box N) =
        Φ.Qspec (box N)) ∧
    -- (2)
    (∀ ω : QLState ι, ω.IsFrustrationFree Φ → ω.val = ω₀.val) ∧
    -- (3), (4), (5)
    ∃ (S₁ : (ℓ : ℕ) → selfAdjoint (LocalAlg ι (ΓR Γ ℓ)) →ₗ[ℝ] selfAdjoint (LocalAlg ι (ΓR Γ (2 * ℓ))))
      (S₂ : (ℓ : ℕ) → selfAdjoint (LocalAlg ι (ΓR Γ ℓ)) →ₗ[ℝ] selfAdjoint (LocalAlg ι (ΓL Γ (2 * ℓ))))
      (Θ : (ℓ : ℕ) → LocalAlg ι (box ℓ) →ₗ[ℂ] LocalAlg ι (ΓR Γ (2 * ℓ)))
      (f : ℕ → ℕ → ℝ) (C₁ C₂ : ℕ → ℝ),
      (∀ t s, 0 ≤ f t s) ∧ (∃ M : ℝ, ∀ t s, f t s ≤ M) ∧
      Tendsto (fun s => limsup (fun t => f t s) atTop) atTop (𝓝 0) ∧
      (∀ ℓ, 0 ≤ C₁ ℓ ∧ ∀ A, ‖((S₁ ℓ A : selfAdjoint _) : LocalAlg ι (ΓR Γ (2 * ℓ)))‖ ≤
        C₁ ℓ * ‖(A : LocalAlg ι (ΓR Γ ℓ))‖) ∧
      (∀ ℓ, 0 ≤ C₂ ℓ ∧ ∀ A, ‖((S₂ ℓ A : selfAdjoint _) : LocalAlg ι (ΓL Γ (2 * ℓ)))‖ ≤
        C₂ ℓ * ‖(A : LocalAlg ι (ΓR Γ ℓ))‖) ∧
      ∀ ℓ N : ℕ, 3 * ℓ ≤ N →
        -- (30)
        (∀ A : selfAdjoint (LocalAlg ι (ΓR Γ ℓ)),
          ‖Matrix.toEuclideanLin
            (Complex.I • (ext (box N) (Φ.Qspec (ΓR Γ N)) * ext (box N) (A : LocalAlg ι (ΓR Γ ℓ))) -
              (ext (box N) (Φ.Qspec (ΓR Γ N)) * ext (box N) ((S₁ ℓ A : selfAdjoint _) : LocalAlg ι (ΓR Γ (2 * ℓ))) +
                Complex.I • (ext (box N) (Φ.Qspec (ΓL Γ N)) *
                  ext (box N) ((S₂ ℓ A : selfAdjoint _) : LocalAlg ι (ΓL Γ (2 * ℓ)))))) (Ωv N)‖ ≤
            ‖(A : LocalAlg ι (ΓR Γ ℓ))‖ * f N ℓ) ∧
        -- (31)
        (∀ B : LocalAlg ι (box ℓ),
          ‖Matrix.toEuclideanLin (ext (box N) (Φ.Qspec (ΓL Γ N)) * ext (box N) B -
              ext (box N) (Θ ℓ B)) (Ωv N)‖ ≤ ‖B‖ * f N ℓ) ∧
        -- (32)
        ‖ext (box N) (Φ.Qspec (ΓR Γ N)) -
            ext (box N) (Φ.Qspec (ΓR Γ (3 * ℓ))) * ext (box N) (Φ.Qspec (ΓR Γ N \ ΓR Γ (2 * ℓ)))‖ *
          (1 + C₁ ℓ) ≤ f N ℓ ∧
        ‖ext (box N) (Φ.Qspec (ΓL Γ N)) -
            ext (box N) (Φ.Qspec (ΓL Γ (3 * ℓ))) * ext (box N) (Φ.Qspec (ΓL Γ N \ ΓL Γ (2 * ℓ)))‖ *
          (1 + C₂ ℓ) ≤ f N ℓ

end HaagDuality2D

end


