-- Prove2me | Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
-- name    : CovariantLearning_Rep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:14.620957+00:00
-- url     : https://prove2.me/theorems/c18a52ae-41e2-55fb-9805-cad0da1461da
-- title:
--   Representations, isotypic decompositions, S_G(H), D_st, U_G(H), Haar measures, Pur_G(ρ), Ω_{G,n}(ρ), covariant channels, isometries and dilations, Ω_{G,n}(Λ), parameters D_G, K_G, C′_G, …
-- statement:
--   # Group representations, isotypic data, invariant states, purifications, covariant channels
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 3.1 (pp. 10-11, Eqs. (29)-(40)),
--   Sec. 3.3 (p. 15, Eqs. (78)-(79)), Sec. 3.4 (pp. 16-17, Eqs. (88)-(99)), Sec. 4.1 (p. 20,
--   Eq. (104)), Sec. 5.1 (p. 25, Eqs. (124)-(125)), Thm. 13 (p. 41, Eq. (274)), Thm. 26 (p. 70,
--   Eq. (429)), Appendix B (p. 63, Eqs. (359)-(360)).
--
--   Conventions.
--   * A unitary representation of a group `G` on `ℂ^ι` is a monoid homomorphism
--     `U : G →* unitary (Matrix ι ι ℂ)`; for a compact topological group the theorems add
--     continuity of `g ↦ U g` (declared reading: the paper invokes Peter-Weyl and Haar integrals).
--     Derived representations (`Ū₁ ⊗ U₂`, `U₁ ⊗ Ū₂ ⊗ U₂`) are passed as matrix-valued functions
--     `G → Matrix ι ι ℂ`; every definition below only uses such functions.
--   * An isotypic decomposition (Eqs. (29)-(30)) is recorded as data: a finite label set `Λ`, irrep
--     dimensions `dim λ = d_λ`, multiplicities `mult λ = m_λ`, irreducible pairwise inequivalent
--     unitary representations `irr λ` and a unitary `T : ℂ^ι → ⊕_λ ℂ^{d_λ} ⊗ ℂ^{m_λ}` with
--     `T U(g) T† = ⊕_λ U_λ(g) ⊗ 1_{m_λ}`. Multiplicities are independent of the choice; theorems
--     quantify over every such decomposition. Labels with `m_λ = 0` may be present; every sum below
--     then gets the summand `0`, as in the paper's convention "all sums run over `λ` with `m_λ > 0`".
--   * `E ≃ H̄` is realised as `ℂ^ι` with the conjugate action; `|1⟩⟩ = Σ_i |ī⟩_E ⊗ |i⟩_H` and
--     `|√ρ⟩⟩ = (1 ⊗ √ρ)|1⟩⟩` (Eqs. (33)-(34)), environment factor first.
--   * Haar probability measures are defined by their characterising property (a left-invariant
--     probability measure, concentrated on the subgroup); they exist and are unique for the compact
--     groups used here, so the choice below is the Haar measure.
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Secs. 3.1, 3.3, 3.4 (pp. 10-17, Eqs. (29)-(40), (78)-(99)), Sec. 4.1 (Eq. (104)), Eqs. (124)-(125), (274), (429), (359)-(360)

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Group representations, isotypic data, invariant states, purifications, covariant channels

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 3.1 (pp. 10-11, Eqs. (29)-(40)),
Sec. 3.3 (p. 15, Eqs. (78)-(79)), Sec. 3.4 (pp. 16-17, Eqs. (88)-(99)), Sec. 4.1 (p. 20,
Eq. (104)), Sec. 5.1 (p. 25, Eqs. (124)-(125)), Thm. 13 (p. 41, Eq. (274)), Thm. 26 (p. 70,
Eq. (429)), Appendix B (p. 63, Eqs. (359)-(360)).

Conventions.
* A unitary representation of a group `G` on `ℂ^ι` is a monoid homomorphism
  `U : G →* unitary (Matrix ι ι ℂ)`; for a compact topological group the theorems add
  continuity of `g ↦ U g` (declared reading: the paper invokes Peter-Weyl and Haar integrals).
  Derived representations (`Ū₁ ⊗ U₂`, `U₁ ⊗ Ū₂ ⊗ U₂`) are passed as matrix-valued functions
  `G → Matrix ι ι ℂ`; every definition below only uses such functions.
* An isotypic decomposition (Eqs. (29)-(30)) is recorded as data: a finite label set `Λ`, irrep
  dimensions `dim λ = d_λ`, multiplicities `mult λ = m_λ`, irreducible pairwise inequivalent
  unitary representations `irr λ` and a unitary `T : ℂ^ι → ⊕_λ ℂ^{d_λ} ⊗ ℂ^{m_λ}` with
  `T U(g) T† = ⊕_λ U_λ(g) ⊗ 1_{m_λ}`. Multiplicities are independent of the choice; theorems
  quantify over every such decomposition. Labels with `m_λ = 0` may be present; every sum below
  then gets the summand `0`, as in the paper's convention "all sums run over `λ` with `m_λ > 0`".
* `E ≃ H̄` is realised as `ℂ^ι` with the conjugate action; `|1⟩⟩ = Σ_i |ī⟩_E ⊗ |i⟩_H` and
  `|√ρ⟩⟩ = (1 ⊗ √ρ)|1⟩⟩` (Eqs. (33)-(34)), environment factor first.
* Haar probability measures are defined by their characterising property (a left-invariant
  probability measure, concentrated on the subgroup); they exist and are unique for the compact
  groups used here, so the choice below is the Haar measure.
-/

namespace CovariantLearning

attribute [local instance] Classical.propDecidable

open MeasureTheory

/-- The unitary group `U(ℂ^ι)` as unitary matrices. -/
abbrev UMat (ι : Type*) [Fintype ι] [DecidableEq ι] := unitary (Matrix ι ι ℂ)

section Haar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized Haar measure of a group `K`: a probability measure invariant under every left
translation (chosen; it exists and is unique for compact groups, which is the only use). -/
def haarGroup (K : Type*) [Group K] [MeasurableSpace K] : Measure K :=
  if h : ∃ μ : Measure K, IsProbabilityMeasure μ ∧ ∀ g : K, μ.map (fun x => g * x) = μ then
    h.choose else 0

/-- The unitaries commuting with every matrix of a family `S` (the group `U_G(H)` of Eq. (38) when
`S` is the image of a representation). -/
def commSet (S : Set (Matrix ι ι ℂ)) : Set (UMat ι) :=
  {V | ∀ X ∈ S, (V : Matrix ι ι ℂ) * X = X * (V : Matrix ι ι ℂ)}

/-- The normalized Haar measure on a closed subgroup `K` of `U(ℂ^ι)`, as a measure on `U(ℂ^ι)`:
a probability measure concentrated on `K` and invariant under left multiplication by elements of
`K` (chosen; it exists and is unique for compact `K`). -/
def haarOn (K : Set (UMat ι)) : Measure (UMat ι) :=
  if h : ∃ μ : Measure (UMat ι), IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ V ∈ K, μ.map (fun W => V * W) = μ then h.choose else 0

/-- Entrywise integral of a matrix-valued function. -/
def matIntegral {α m n : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → Matrix m n ℂ) :
    Matrix m n ℂ :=
  Matrix.of fun a b => ∫ x, F x a b ∂μ

end Haar

section Reps

variable {G : Type*} [Group G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a unitary representation at `g`. -/
abbrev rm (U : G →* UMat ι) (g : G) : Matrix ι ι ℂ := ((U g : UMat ι) : Matrix ι ι ℂ)

/-- A matrix-valued function is a unitary representation. -/
def IsRepFun {k : Type*} [Fintype k] [DecidableEq k] (f : G → Matrix k k ℂ) : Prop :=
  f 1 = 1 ∧ (∀ g h, f (g * h) = f g * f h) ∧ ∀ g, f g ∈ unitary (Matrix k k ℂ)

/-- An irreducible unitary representation on `ℂ^k`, `k ≥ 1`: every operator commuting with the
representation is a scalar (Schur's criterion for unitary representations). -/
def IsIrrepFun {k : ℕ} (f : G → Matrix (Fin k) (Fin k) ℂ) : Prop :=
  IsRepFun f ∧ 0 < k ∧
    ∀ X : Matrix (Fin k) (Fin k) ℂ, (∀ g, X * f g = f g * X) → ∃ c : ℂ, X = c • 1

/-- Two representations are inequivalent: the only intertwiner is zero. -/
def Inequiv {k k' : ℕ} (f : G → Matrix (Fin k) (Fin k) ℂ) (f' : G → Matrix (Fin k') (Fin k') ℂ) :
    Prop :=
  ∀ T : Matrix (Fin k') (Fin k) ℂ, (∀ g, T * f g = f' g * T) → T = 0

/-- The index type `⊕_λ ℂ^{d_λ} ⊗ ℂ^{m_λ}` of an isotypic decomposition. -/
abbrev IsoIdx (Λ : Type*) (dim mult : Λ → ℕ) := Σ l : Λ, Fin (dim l) × Fin (mult l)

/-- Isotypic decomposition data (Eqs. (29)-(30)): `T` is unitary, `T f(g) T† = ⊕_λ U_λ(g) ⊗ 1`,
the `U_λ` are irreducible and pairwise inequivalent. -/
def IsIsoDecomp (f : G → Matrix ι ι ℂ) (Λ : Type*) [Fintype Λ] [DecidableEq Λ]
    (dim mult : Λ → ℕ) (irr : ∀ l : Λ, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
    (T : Matrix (IsoIdx Λ dim mult) ι ℂ) : Prop :=
  IsUnitaryMap T ∧ (∀ l, IsIrrepFun (irr l)) ∧ (∀ l l', l ≠ l' → Inequiv (irr l) (irr l')) ∧
    ∀ g, T * f g * Tᴴ =
      Matrix.blockDiagonal' fun l => irr l g ⊗ₖ (1 : Matrix (Fin (mult l)) (Fin (mult l)) ℂ)

/-- G-invariant states `S_G(H)` (Eq. (31)). -/
def invStates (f : G → Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  {ρ | IsDensity ρ ∧ ∀ g, f g * ρ * (f g)ᴴ = ρ}

/-- The commutant `Comm(f(G)) = {X : X f(g) = f(g) X ∀g}` as a complex subspace. -/
def commutant (f : G → Matrix ι ι ℂ) : Submodule ℂ (Matrix ι ι ℂ) :=
  (Subalgebra.centralizer ℂ (Set.range f)).toSubmodule

/-- `D_st` (Eq. (104)): the dimension of the commutant of `U(G)`, which equals `Σ_{λ} m_λ²`
(Schur's lemma; the paper records this equality in Prop. 6 and Sec. 4.1). -/
def Dst (f : G → Matrix ι ι ℂ) : ℕ := Module.finrank ℂ (commutant f)

/-- The canonical purification `|√ρ⟩⟩ = (1_E ⊗ √ρ)|1_d⟩⟩ ∈ E ⊗ H` (Eqs. (33)-(34)). -/
def canonPur (ρ : Matrix ι ι ℂ) : ι × ι → ℂ := choiVec (msqrt ρ)

/-- G-invariant purifications `Pur_G(ρ)` (Eq. (36)): `Tr_E |ψ⟩⟨ψ| = ρ` and
`(Ū(g) ⊗ U(g))|ψ⟩ = |ψ⟩`. -/
def purG (f : G → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Set (ι × ι → ℂ) :=
  {ψ | ptrace1 (outer ψ ψ) = ρ ∧ ∀ g, (mconj (f g) ⊗ₖ f g) *ᵥ ψ = ψ}

/-- `U_G(H)` (Eq. (38)): unitaries commuting with every `U(g)`. -/
def UG (f : G → Matrix ι ι ℂ) : Set (UMat ι) := commSet (Set.range f)

/-- Regrouping `(E ⊗ H)^{⊗n} → E^{⊗n} ⊗ H^{⊗n}` of an `n`-fold tensor power of a vector. -/
def regroupPow {α β : Type*} (n : ℕ) (ψ : α × β → ℂ) : (Fin n → α) × (Fin n → β) → ℂ :=
  fun p => ∏ i, ψ (p.1 i, p.2 i)

/-- The randomized `n`-fold purification `Ω_{G,n}(ρ)` (Eqs. (78)-(79)):
`∫_{U_G(H)} dV (V̄^{⊗n} ⊗ 1)(|√ρ⟩⟩⟨⟨√ρ|)^{⊗n}(V̄^{⊗n} ⊗ 1)†`, an operator on `E^{⊗n} ⊗ H^{⊗n}`. -/
def OmegaState (f : G → Matrix ι ι ℂ) (n : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix ((Fin n → ι) × (Fin n → ι)) ((Fin n → ι) × (Fin n → ι)) ℂ :=
  matIntegral (haarOn (UG f)) fun V =>
    let ψ := (mconj (V : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ canonPur ρ
    outer (regroupPow n ψ) (regroupPow n ψ)

end Reps

section Channels

variable {G : Type*} [Group G]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The linear map with Choi operator `J` (inverse of `choi`): `Λ(X)_{ab} = Σ_{ij} X_{ij} J_{(i,a),(j,b)}`. -/
def choiToMap (J : Matrix (ι × κ) (ι × κ) ℂ) : LMap ι κ where
  toFun X := Matrix.of fun a b => ∑ i, ∑ j, X i j * J (i, a) (j, b)
  map_add' X Y := by
    ext a b
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b
    simp [Finset.mul_sum, mul_assoc]

/-- G-covariant channels `CovChan_G(I, O)` (Eq. (88)). -/
def covChan (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) : Set (LMap ι κ) :=
  {Λ | IsCPTP Λ ∧ ∀ g X, Λ (f₁ g * X * (f₁ g)ᴴ) = f₂ g * Λ X * (f₂ g)ᴴ}

/-- G-covariant isometries `W_G` (Eqs. (96), (359)): isometries `W` with `W f₁(g) = f₂(g) W`. -/
def covIso (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) : Set (Matrix κ ι ℂ) :=
  {W | IsIsometry W ∧ ∀ g, W * f₁ g = f₂ g * W}

/-- The representation `U₁ ⊗ Ū₂` of the environment `E ≃ I ⊗ Ō` (Eq. (90)). -/
def envRep (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) (g : G) :
    Matrix (ι × κ) (ι × κ) ℂ := f₁ g ⊗ₖ mconj (f₂ g)

/-- The representation `Ū₁ ⊗ U₂` on `Ī ⊗ O`, under which Choi operators of covariant channels are
invariant (Eq. (89)). -/
def choiRep (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) (g : G) :
    Matrix (ι × κ) (ι × κ) ℂ := mconj (f₁ g) ⊗ₖ f₂ g

/-- The representation `(U₁ ⊗ Ū₂) ⊗ U₂` on `E ⊗ O` (Eqs. (92), (94)). -/
def dilRep (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) (g : G) :
    Matrix ((ι × κ) × κ) ((ι × κ) × κ) ℂ := envRep f₁ f₂ g ⊗ₖ f₂ g

/-- The Stinespring dilation `W : I → E ⊗ O` built from the canonical purification of `J_Λ`
(Eq. (91)): `W|i⟩ = (1_E ⊗ ⟨i|_Ī ⊗ 1_O)|√J_Λ⟩⟩`, i.e. `W_{(e,o),i} = (√J_Λ)_{(i,o),e}`. -/
def canonDil (Λ : LMap ι κ) : Matrix ((ι × κ) × κ) ι ℂ :=
  Matrix.of fun p i => msqrt (choi Λ) (i, p.2) p.1

/-- The Stinespring channel `X ↦ Tr_E[W X W†]`. -/
def stinespringMap (W : Matrix ((ι × κ) × κ) ι ℂ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ptrace1 (W * X * Wᴴ)

/-- G-covariant Stinespring dilations `Dil_G(Λ)` (Eq. (97)). -/
def dilG (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) (Λ : LMap ι κ) :
    Set (Matrix ((ι × κ) × κ) ι ℂ) :=
  {W | (∀ X, stinespringMap W X = Λ X) ∧ W ∈ covIso f₁ (dilRep f₁ f₂)}

/-- Regrouping `(E ⊗ O)^{⊗n} → E^{⊗n} ⊗ O^{⊗n}` of `W^{⊗n}`. -/
def regroupTpow {α β γ : Type*} (n : ℕ) (W : Matrix (α × β) γ ℂ) :
    Matrix ((Fin n → α) × (Fin n → β)) (Fin n → γ) ℂ :=
  Matrix.of fun p x => ∏ i, W (p.1 i, p.2 i) (x i)

/-- The randomized `n`-fold Stinespring dilation channel `Ω_{G,n}(Λ)` (Eq. (99)):
`E_{W ∼ Dil_G(Λ)}[W^{⊗n}(·)W^{†⊗n}]`, the dilation `W = (V̄ ⊗ 1_O) W_can` being randomized by a
Haar random `V ∈ U_G(Ī ⊗ O)` for the representation `Ū₁ ⊗ U₂` (the pushforward of the Haar measure
on `Pur_G(J_Λ)`, Eq. (98)). Output registers are ordered `E^{⊗n} ⊗ O^{⊗n}`. -/
def OmegaChan (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ) (n : ℕ) (Λ : LMap ι κ)
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix ((Fin n → ι × κ) × (Fin n → κ)) ((Fin n → ι × κ) × (Fin n → κ)) ℂ :=
  matIntegral (haarOn (UG (choiRep f₁ f₂))) fun V =>
    let W := (mconj (V : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * canonDil Λ
    regroupTpow n W * X * (regroupTpow n W)ᴴ

end Channels

section Params

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `L = #{λ : m_λ > 0}` (Eq. (124)). -/
def parL (m : Λ → ℕ) : ℕ := (Finset.univ.filter fun l => 0 < m l).card

/-- `D_G = Σ_λ m_λ M_λ` (Eqs. (124), (274)). -/
def parD (m M : Λ → ℕ) : ℝ := ∑ l, (m l : ℝ) * M l

/-- `K_G = Σ_λ m_λ` (Eq. (124)). -/
def parK (m : Λ → ℕ) : ℝ := ∑ l, (m l : ℝ)

/-- `D′_G = D_G + K_G log(4L)` (Eq. (124)). -/
def parD' (m M : Λ → ℕ) : ℝ := parD m M + parK m * Real.log (4 * parL m)

/-- `d_I = Σ_λ d_λ m_λ` (Eq. (125)). -/
def pardI (dim m : Λ → ℕ) : ℝ := ∑ l, (dim l : ℝ) * m l

/-- `C′_G = d_I⁻¹ (Σ_λ m_λ √(d_λ M_λ))²` (Eq. (125)). -/
def parC' (dim m M : Λ → ℕ) : ℝ :=
  (pardI dim m)⁻¹ * (∑ l, (m l : ℝ) * Real.sqrt ((dim l : ℝ) * M l)) ^ 2

/-- `D″_G = Σ_λ m_λ (M_λ - m_λ)` (Eq. (274)), in real arithmetic. -/
def parD'' (m M : Λ → ℕ) : ℝ := ∑ l, (m l : ℝ) * ((M l : ℝ) - m l)

/-- `C_G = d_I⁻¹ (Σ_λ m_λ √(d_λ (M_λ - m_λ)))²` (Eq. (429)), in real arithmetic. -/
def parC (dim m M : Λ → ℕ) : ℝ :=
  (pardI dim m)⁻¹ * (∑ l, (m l : ℝ) * Real.sqrt ((dim l : ℝ) * ((M l : ℝ) - m l))) ^ 2

end Params

section HaarIso

variable {G : Type*} [Group G]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The canonical isometric inclusion `ℂ^m → ℂ^M` onto the first `m` coordinates. -/
def firstCols (M m : ℕ) : Matrix (Fin M) (Fin m) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then 1 else 0

/-- The Haar measure on `W_G` (Appendix B, p. 63): the product over `λ` of the unitarily invariant
measures on the multiplicity isometries `W_λ = V_λ ι_{m_λ}` (`V_λ` Haar on `U(M_λ)`), transported
to `W = T₂† (⊕_λ 1_{d_λ} ⊗ W_λ) T₁` by the isotypic decompositions `T₁` of `U₁` and `T₂` of `U₂`
with common labels. -/
def haarCovIso {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (dim m M : Λ → ℕ)
    (T₁ : Matrix (IsoIdx Λ dim m) ι ℂ) (T₂ : Matrix (IsoIdx Λ dim M) κ ℂ) :
    Measure (Matrix κ ι ℂ) :=
  (haarGroup (∀ l : Λ, UMat (Fin (M l)))).map fun V =>
    T₂ᴴ * Matrix.blockDiagonal' (fun l =>
      (1 : Matrix (Fin (dim l)) (Fin (dim l)) ℂ) ⊗ₖ (((V l : UMat (Fin (M l))) :
        Matrix (Fin (M l)) (Fin (M l)) ℂ) * firstCols (M l) (m l))) * T₁

end HaarIso

end CovariantLearning


