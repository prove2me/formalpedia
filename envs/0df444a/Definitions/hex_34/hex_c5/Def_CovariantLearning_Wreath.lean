-- Prove2me | Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath
-- name    : CovariantLearning_Wreath
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:46.720984+00:00
-- url     : https://prove2.me/theorems/34c531d8-0a57-5d41-9bd0-396e6058e4b0
-- title:
--   The wreath product Wr_n, its representation R, wreath Fourier transforms, adapted generalized Schur transforms, and the circuits of Figs. 1 and 2(a)
-- statement:
--   # The wreath product `G ≀ S_n`, its representation `R`, wreath-product Fourier transforms,
--   generalized Schur transforms, and the circuits of Figs. 1 and 2(a)
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 3.2 (p. 11, Eqs. (41)-(46)),
--   Sec. 3.2 (p. 14, definition of `U^{(Wr_n)}_Sch` after Eq. (76)), Sec. 3.3 (p. 15, Eqs. (81)-(83);
--   Fig. 1, p. 16), Sec. 3.4 (pp. 17-18, Fig. 2(a)).
--
--   Conventions.
--   * `Wr G n = (Fin n → G) × S_n` with the product `(g, σ)(h, τ) = ((g_i h_{σ⁻¹(i)})_i, στ)`
--     (Eq. (42)); `R(g, σ) = (U(g₁) ⊗ ⋯ ⊗ U(gₙ)) π(σ)` (Eqs. (43)-(44)).
--   * For a finite group, the Fourier transform `QFT_{Wr_n}` (Eq. (83)) is written for a complete
--     system of pairwise inequivalent irreducible unitary representations `η_ξ` of `Wr_n` (given as
--     matrices); a generalized Schur transform is a unitary `U_Sch : H^{⊗n} → ⊕_ξ ℂ^{d_ξ} ⊗ ℂ^{u_ξ}`
--     with `U_Sch R(w) U_Sch† = ⊕_ξ η_ξ(w) ⊗ 1` **for the same matrices `η_ξ`** (Eqs. (56)-(57)).
--     The paper fixes one such pair (the induced little-group basis of [BPS+26] and the
--     Young–Yamanouchi basis); the circuits are written for every consistent pair, which includes the
--     paper's (declared generalization in Theorems 4 and 5).
--   * Fig. 1/2(a): the Fourier index `j` is discarded as a padded register (indices compared as
--     natural numbers); `τ_{Ū_α}` is prepared conditionally on the measured label `α` (the state is
--     block diagonal in `α` at that point, so coherent and incoherent conditioning agree); the
--     environment register is produced by `Ū_Sch†`, the entrywise complex conjugate of the Schur
--     transform (Figs. 1, 2: `\overline{U}^{(Wr_n)†}_{Sch}`). The output is ordered `E^{⊗n} ⊗ H^{⊗n}`
--     (resp. `E^{⊗n} ⊗ O^{⊗n}`).
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 3.2 (pp. 11-14, Eqs. (41)-(46), (56)-(57)), Sec. 3.3 (p. 15, Eqs. (81)-(83), Fig. 1), Sec. 3.4 (Fig. 2(a), p. 18)

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# The wreath product `G ≀ S_n`, its representation `R`, wreath-product Fourier transforms,
generalized Schur transforms, and the circuits of Figs. 1 and 2(a)

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 3.2 (p. 11, Eqs. (41)-(46)),
Sec. 3.2 (p. 14, definition of `U^{(Wr_n)}_Sch` after Eq. (76)), Sec. 3.3 (p. 15, Eqs. (81)-(83);
Fig. 1, p. 16), Sec. 3.4 (pp. 17-18, Fig. 2(a)).

Conventions.
* `Wr G n = (Fin n → G) × S_n` with the product `(g, σ)(h, τ) = ((g_i h_{σ⁻¹(i)})_i, στ)`
  (Eq. (42)); `R(g, σ) = (U(g₁) ⊗ ⋯ ⊗ U(gₙ)) π(σ)` (Eqs. (43)-(44)).
* For a finite group, the Fourier transform `QFT_{Wr_n}` (Eq. (83)) is written for a complete
  system of pairwise inequivalent irreducible unitary representations `η_ξ` of `Wr_n` (given as
  matrices); a generalized Schur transform is a unitary `U_Sch : H^{⊗n} → ⊕_ξ ℂ^{d_ξ} ⊗ ℂ^{u_ξ}`
  with `U_Sch R(w) U_Sch† = ⊕_ξ η_ξ(w) ⊗ 1` **for the same matrices `η_ξ`** (Eqs. (56)-(57)).
  The paper fixes one such pair (the induced little-group basis of [BPS+26] and the
  Young–Yamanouchi basis); the circuits are written for every consistent pair, which includes the
  paper's (declared generalization in Theorems 4 and 5).
* Fig. 1/2(a): the Fourier index `j` is discarded as a padded register (indices compared as
  natural numbers); `τ_{Ū_α}` is prepared conditionally on the measured label `α` (the state is
  block diagonal in `α` at that point, so coherent and incoherent conditioning agree); the
  environment register is produced by `Ū_Sch†`, the entrywise complex conjugate of the Schur
  transform (Figs. 1, 2: `\overline{U}^{(Wr_n)†}_{Sch}`). The output is ordered `E^{⊗n} ⊗ H^{⊗n}`
  (resp. `E^{⊗n} ⊗ O^{⊗n}`).
-/

namespace CovariantLearning

attribute [local instance] Classical.propDecidable

/-- Elements of the wreath product `Wr_n = G ≀ S_n = Gⁿ ⋊ S_n` (Eq. (41)). -/
abbrev Wr (G : Type*) (n : ℕ) := (Fin n → G) × Equiv.Perm (Fin n)

variable {G : Type*} [Group G] {n : ℕ}

/-- The wreath product law (Eq. (42)): `(g, σ)(h, τ) = ((g_i h_{σ⁻¹(i)})_i, στ)`. -/
def wrMul (v w : Wr G n) : Wr G n := (fun i => v.1 i * w.1 (v.2.symm i), v.2 * w.2)

/-- The identity of `Wr_n`. -/
def wrOne : Wr G n := (fun _ => 1, 1)

/-- The representation `R(g, σ) = U(g) π(σ)` of `Wr_n` on `H^{⊗n}` (Eqs. (43)-(44)). -/
def wrRep {ι : Type*} [Fintype ι] [DecidableEq ι] (f : G → Matrix ι ι ℂ) (n : ℕ) (w : Wr G n) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  (Matrix.of fun y x => ∏ i, f (w.1 i) (y i) (x i)) * permOp n ι w.2

/-- A complete system of pairwise inequivalent irreducible unitary representations `η_ξ` of the
finite group `Wr_n` (the index set `\widehat{Wr_n}` of Eq. (83)): each `η_ξ` is a unitary
representation for `wrMul`, irreducible of dimension `d_ξ ≥ 1`; distinct labels are inequivalent;
and `Σ_ξ d_ξ² = |Wr_n|` (completeness). -/
def IsWrIrrepSystem [Fintype G] {Ξ : Type*} [Fintype Ξ] (dims : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ) : Prop :=
  (∀ ξ, η ξ wrOne = 1 ∧ (∀ v w, η ξ (wrMul v w) = η ξ v * η ξ w) ∧
      (∀ w, η ξ w ∈ unitary (Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)) ∧ 0 < dims ξ ∧
      ∀ X, (∀ w, X * η ξ w = η ξ w * X) → ∃ c : ℂ, X = c • 1) ∧
    (∀ ξ ξ', ξ ≠ ξ' → ∀ T : Matrix (Fin (dims ξ')) (Fin (dims ξ)) ℂ,
      (∀ w, T * η ξ w = η ξ' w * T) → T = 0) ∧
    ∑ ξ, dims ξ ^ 2 = Fintype.card (Wr G n)

/-- A generalized Schur transform adapted to the irreducible matrices `η`: a unitary
`U_Sch : ℂ^K → ⊕_ξ ℂ^{d_ξ} ⊗ ℂ^{u_ξ}` with `U_Sch R(w) U_Sch† = ⊕_ξ η_ξ(w) ⊗ 1_{u_ξ}`
(Eqs. (56)-(57); `u_ξ` is the multiplicity of `η_ξ`, possibly `0`). -/
def IsAdaptedSchur {K : Type*} [Fintype K] [DecidableEq K] {Ξ : Type*} [Fintype Ξ]
    [DecidableEq Ξ] (R : Wr G n → Matrix K K ℂ) (dims u : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
    (Usch : Matrix (IsoIdx Ξ dims u) K ℂ) : Prop :=
  IsUnitaryMap Usch ∧ ∀ w, Usch * R w * Uschᴴ =
    Matrix.blockDiagonal' fun ξ => η ξ w ⊗ₖ (1 : Matrix (Fin (u ξ)) (Fin (u ξ)) ℂ)

/-- The quantum Fourier transform over `Wr_n` (Eq. (83)):
`QFT|w⟩ = Σ_ξ Σ_{i,j} √(d_ξ/|Wr_n|) [η_ξ(w)]_{ij} |ξ, i, j⟩`. -/
def wrQFT [Fintype G] {Ξ : Type*} [Fintype Ξ] (dims : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ) :
    Matrix (Σ ξ, Fin (dims ξ) × Fin (dims ξ)) (Wr G n) ℂ :=
  Matrix.of fun a w =>
    (Real.sqrt ((dims a.1 : ℝ) / Fintype.card (Wr G n)) : ℂ) * η a.1 w a.2.1 a.2.2

/-- Plus state on `ℂ[Wr_n]` (Eq. (81)), controlled `R₁†` before and controlled `R₂` after a map
`Φ`: the operator `|Wr_n|⁻¹ Σ_{v,w} |v⟩⟨w| ⊗ R₂(v) Φ(R₁(v)† X R₁(w)) R₂(w)†`. With `R₁ = 1` and
`Φ = id` this is the state of Fig. 1 after `ctrl-R`. -/
def ctrlPlus [Fintype G] {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁] [Fintype K₂]
    [DecidableEq K₂] (R₁ : Wr G n → Matrix K₁ K₁ ℂ) (R₂ : Wr G n → Matrix K₂ K₂ ℂ)
    (Φ : Matrix K₁ K₁ ℂ → Matrix K₂ K₂ ℂ) (X : Matrix K₁ K₁ ℂ) :
    Matrix (Wr G n × K₂) (Wr G n × K₂) ℂ :=
  Matrix.of fun p q => ((Fintype.card (Wr G n) : ℂ)⁻¹) *
    (R₂ p.1 * Φ ((R₁ p.1)ᴴ * X * R₁ q.1) * (R₂ q.1)ᴴ) p.2 q.2

/-- The common tail of the circuits of Figs. 1 and 2(a), applied to the state `Y` on
`ℂ[Wr_n] ⊗ K`: apply `QFT_{Wr_n}`, discard the Fourier index `j`, prepare `τ_{Ū_α}` conditioned on
the irrep label, and apply `Ū_Sch†` (entrywise conjugate of `U_Sch`) to produce `E^{⊗n}`.
The result is an operator on `E^{⊗n} ⊗ K` (`E^{⊗n}` indexed like `H^{⊗n}` by `Fin n → ε`). -/
def wrTail [Fintype G] {K : Type*} [Fintype K] [DecidableEq K] {ε : Type*} [Fintype ε]
    [DecidableEq ε] {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] (dims u : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
    (Usch : Matrix (IsoIdx Ξ dims u) (Fin n → ε) ℂ) (Y : Matrix (Wr G n × K) (Wr G n × K) ℂ) :
    Matrix ((Fin n → ε) × K) ((Fin n → ε) × K) ℂ :=
  let F := wrQFT dims η ⊗ₖ (1 : Matrix K K ℂ)
  let Z := F * Y * Fᴴ
  -- discard the (padded) Fourier index `j`
  let Zt : Matrix ((Σ ξ, Fin (dims ξ)) × K) ((Σ ξ, Fin (dims ξ)) × K) ℂ :=
    Matrix.of fun p q => ∑ j : Fin (dims p.1.1),
      if hj : (j : ℕ) < dims q.1.1 then
        Z (⟨p.1.1, (p.1.2, j)⟩, p.2) (⟨q.1.1, (q.1.2, ⟨j, hj⟩)⟩, q.2) else 0
  -- prepare `τ_{U_ξ}` conditioned on the label `ξ`
  let Wst : Matrix (IsoIdx Ξ dims u × K) (IsoIdx Ξ dims u × K) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1.1 then
        (if (p.1.2.2 : ℕ) = (q.1.2.2 : ℕ) then ((u p.1.1 : ℂ)⁻¹) else 0) *
          Zt (⟨p.1.1, p.1.2.1⟩, p.2) (⟨q.1.1, q.1.2.1⟩, q.2)
      else 0
  let S := (mconj Usch)ᴴ ⊗ₖ (1 : Matrix K K ℂ)
  S * Wst * Sᴴ

/-- The random purification circuit of Fig. 1 (finite `G`), as a map on operators on `H^{⊗n}`
with output on `E^{⊗n} ⊗ H^{⊗n}`. -/
def purCircuit [Fintype G] {ι : Type*} [Fintype ι] [DecidableEq ι] (f : G → Matrix ι ι ℂ)
    {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] (dims u : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
    (Usch : Matrix (IsoIdx Ξ dims u) (Fin n → ι) ℂ) (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix ((Fin n → ι) × (Fin n → ι)) ((Fin n → ι) × (Fin n → ι)) ℂ :=
  wrTail dims u η Usch (ctrlPlus (fun _ => 1) (wrRep f n) id X)

/-- The random dilation superchannel of Fig. 2(a) (finite `G`) applied to a map `Φ` on
`L(I^{⊗n}) → L(O^{⊗n})` (in the theorem `Φ = Λ^{⊗n}`): controlled `R₁†` on the input, the slot
`Φ`, controlled `R₂`, then the tail with the Fourier transform and the Schur transform of the
representation `Ū₁ ⊗ U₂` on `Ī ⊗ O`. Output on `E^{⊗n} ⊗ O^{⊗n}` with `E = I ⊗ Ō`. -/
def dilSuperCircuit [Fintype G] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (f₁ : G → Matrix ι ι ℂ) (f₂ : G → Matrix κ κ ℂ)
    {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] (dims u : Ξ → ℕ)
    (η : ∀ ξ, Wr G n → Matrix (Fin (dims ξ)) (Fin (dims ξ)) ℂ)
    (Usch : Matrix (IsoIdx Ξ dims u) (Fin n → ι × κ) ℂ)
    (Φ : Matrix (Fin n → ι) (Fin n → ι) ℂ → Matrix (Fin n → κ) (Fin n → κ) ℂ)
    (X : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix ((Fin n → ι × κ) × (Fin n → κ)) ((Fin n → ι × κ) × (Fin n → κ)) ℂ :=
  wrTail dims u η Usch (ctrlPlus (wrRep f₁ n) (wrRep f₂ n) Φ X)

end CovariantLearning


