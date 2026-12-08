-- Prove2me | Definitions.hex_f7.hex_0f.Def_ManyBodyChirality_StringOps
-- name    : ManyBodyChirality_StringOps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:34.384903+00:00
-- url     : https://prove2.me/theorems/f70fef49-27eb-5561-be92-b20d22b6c8db
-- title:
--   Loop stabilizers, Pauli string and LU-string operators, charge measurements and the T-junction spin
-- statement:
--   On the honeycomb torus with the $\mathbb Z_d^{(k)}$ state $\rho$:
--
--   1. A **loop stabilizer** is $W_F=\prod_{f\in F}S_f$ for a finite set of faces $F$ (eq. (37)); $W_F$ **encloses** the ball of radius $r_1$ around $p$ within radius $r_2$ if $F$ contains every face meeting that ball and all faces of $F$ lie in the ball of radius $r_2$.
--   2. A **Pauli string operator** of the $\mathbb Z_d^{(k)}$ model with endpoints $p,q$ (endpoint radius $c$), supported in a set $T$: a generalized Pauli operator (up to a phase) supported in $T$ commuting with every $S_f$ and every $g_e$ whose sites avoid the balls of radius $c$ around $p$ and $q$ — the property of truncated loop stabilizers used throughout (pp. 15–16, Fig. 1); its support must also lie in a ball of radius $R$ with $4R<L$ (a disk of the torus, as on the paper's plane), which excludes the non-contractible closed strings of the torus.
--   3. An **LU-string operator** of depth $r$ and range $s$ for $\rho$ is $\tilde N=V^\dagger NV$ with $V$ a depth-$r$ range-$s$ circuit such that $V\rho V^\dagger$ is $\rho$ or $\rho^*$ (the $\mathbb Z_d^{(-k)}$ state) and $N$ a Pauli string operator of $V\rho V^\dagger$ (eq. (54)).
--   4. The **charge measurement** of $\tilde N$ by $W_F$ is $\mathrm{Tr}[W_F\,\tilde N\rho\tilde N^\dagger]$ (eq. (63)).
--   5. The **T-junction spin** of $(N_1,N_2,N_3)$ is $\theta(N_1,N_2,N_3)=\mathrm{Tr}[N_3^\dagger N_2^\dagger N_1^\dagger N_3N_2N_1\rho]$ (eqs. (44), (104)).
--   6. The **corridor** of a T-junction arm around a face $f_0$ is the ball of radius $c$ around the junction point together with one of the three sectors of $f_0$ (Fig. 5 layout).
--
--   **Formalization Note** "Pauli string operator" is defined by its commutation property rather than as a truncation: this includes every truncation of a loop stabilizer and also the products of strings that eq. (103) combines into longer strings.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 15–18 (eqs. (37)–(44)), pp. 21–23 (eqs. (54)–(57), (62)–(63)), pp. 29–31 (eqs. (102)–(104), Fig. 5)

import Mathlib
import Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit
import Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification

open Matrix

namespace ManyBodyChirality

/-!
# Loop stabilizers, Pauli string operators, LU-string operators, charges and the T-junction spin

T. D. Ellison et al., *Many-body chirality of topological stabilizer states*, arXiv:2606.20472v1,
Section 2.3 (eqs. (37)–(44), pp. 15–18), Section 3 (eqs. (54)–(57), (62), (71), (102)–(104),
pp. 21–30).

* A **loop stabilizer** `W_ℓ = ∏_{f ∈ R} S_f` is the product of the plaquette stabilizers of a
  finite set of faces `R` (eq. (37)); `ℓ` is the boundary of `R`.
* A **Pauli string operator** is a truncation of a loop stabilizer (Fig. 1, `W_ℓ = M M'`); it
  commutes with the strong- and weak-symmetry generators `S_f`, `g_e` except near its endpoints
  (pp. 15–16).
* An **LU-string operator** of depth `r` for `ρ` is `Ñ = V† N V` with `V` a depth-`r` local
  circuit mapping `ρ` to `ρ` or to `ρ*` and `N` a Pauli string operator of the image state
  (eq. (54); `ρ*` is the `ℤ_d^{(-k)}` state, eq. (33)). Pauli strings of `ρ` are the case `V = 1`.
* Anyon charges inside a ball are measured by `Tr[W σ]`, `σ = ÑρÑ†`, with `W` a loop stabilizer of
  `ρ` enclosing the ball (eqs. (62), (63), (71)).
* The T-junction of Fig. 5 is laid out around a face `f₀`: the arms run in the three sectors of
  `f₀` (`sector3`), counterclockwise `R₁`, `R₂`, `R₃`; `tCorridor` is the region allowed to the
  string operators of one arm.
* The **T-junction spin** of a triple of string operators is
  `θ(N₁, N₂, N₃) = Tr[N₃† N₂† N₁† N₃ N₂ N₁ ρ]` (eqs. (44), (104)).

**Formalization Note.**
* `loopStab F` is the product over the face list of `F` (the plaquette stabilizers commute).
* `IsPauliStringIn d k m N p q c cor`: `N` is a generalized Pauli operator (up to a phase)
  supported in `cor` (the corridor, `Finset.univ` when unrestricted) that commutes with every
  plaquette stabilizer and every edge operator of the `ℤ_d^{(k)}` model whose sites avoid the
  balls of radius `c` around the endpoints `p`, `q`. This is the property of Pauli string
  operators the paper uses ("they commute with both strong and weak symmetry generators except
  near their endpoints", p. 15); every truncation of a loop stabilizer with endpoints at `p`, `q`
  has it, and so do the products of strings the paper combines (eq. (103)).
* The paper's strings live on the plane: a truncation of the loop stabilizer of a finite region
  (Fig. 1). On the torus the commutation property alone would also admit non-contractible
  closed strings (logical operators of the torus, which commute with every `S_f` and `g_e` and
  are not products of plaquette stabilizers); they are not string operators in the paper's
  sense. So `IsPauliStringIn` also requires the support of `N` to lie in a ball of radius `R`
  with `4R < L` (`L = side m`), which contains no non-contractible cycle of the torus.
* `Encloses F p r₁ r₂`: the face set `F` contains every face meeting the ball of radius `r₁` around
  `p` and every face of `F` lies in the ball of radius `r₂` around `p`; then `W_F` is a loop
  stabilizer enclosing that ball.
-/

variable (d : ℕ) [NeZero d] (k : ℤ) (m : ℕ)

/-- The loop stabilizer `W_F = ∏_{f ∈ F} S_f` (eq. (37)). -/
noncomputable def loopStab (F : Finset (Face m)) : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
  (F.toList.map (faceStab d k m)).prod

/-- The Pauli operator `⊗_v X^{a_v} Z^{b_v}` on the torus. -/
noncomputable def pauliOp (a b : Vert m → ZMod d) : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ :=
  prodOp fun v => pauliXZ d (a v) (b v)

/-- `N` is a Pauli string operator of the `ℤ_d^{(k)}` model with endpoints `p`, `q` (endpoint
radius `c`) supported in `cor`: a Pauli operator (up to a phase) supported in `cor` and inside a
disk of the torus (a ball of radius `R` with `4R < side m`, so the string is contractible as on
the paper's plane) that commutes with every plaquette stabilizer `S_f` and every edge operator
`g_e` whose sites avoid the balls of radius `c` around `p` and `q`. -/
def IsPauliStringIn (N : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (p q : Vert m) (c : ℕ)
    (cor : Finset (Vert m)) : Prop :=
  ∃ (z : ℂ) (a b : Vert m → ZMod d), ‖z‖ = 1 ∧ (∀ v, v ∉ cor → a v = 0 ∧ b v = 0) ∧
    (∃ (o : Vert m) (R : ℕ), 4 * R < side m ∧ ∀ v, v ∉ ball o R → a v = 0 ∧ b v = 0) ∧
    N = z • pauliOp d m a b ∧
    (∀ f : Face m, (∀ v ∈ faceVerts f, v ∉ ball p c ∧ v ∉ ball q c) →
      N * faceStab d k m f = faceStab d k m f * N) ∧
    (∀ e : Edge m, (blackEnd e ∉ ball p c ∧ blackEnd e ∉ ball q c ∧
        whiteEnd e ∉ ball p c ∧ whiteEnd e ∉ ball q c) →
      N * edgeOp d k m e = edgeOp d k m e * N)

/-- `Ñ` is an LU-string operator of depth `r` and gate range `s` for the `ℤ_d^{(k)}` state with
endpoints `p`, `q`: `Ñ = V† N V`, `V` a depth-`r` range-`s` circuit with `VρV† = ρ'`, `ρ'` the
`ℤ_d^{(k)}` state or its complex conjugate (the `ℤ_d^{(-k)}` state), `N` a Pauli string operator
of `ρ'` with endpoints `p`, `q` whose truncation set lies in `cor`. -/
def IsLUStringIn (r s c : ℕ) (cor : Finset (Vert m))
    (Nt : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (p q : Vert m) : Prop :=
  ∃ (k' : ℤ) (V N : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ),
    (k' = k ∨ k' = -k) ∧ IsCircuit hdist r s V ∧ V * rho d k m * Vᴴ = rho d k' m ∧
    IsPauliStringIn d k' m N p q c cor ∧ Nt = Vᴴ * N * V

/-- An LU-string operator with no corridor restriction. -/
def IsLUString (r s c : ℕ) (Nt : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) (p q : Vert m) :
    Prop :=
  IsLUStringIn d k m r s c Finset.univ Nt p q

/-- `W_F` encloses the ball of radius `r₁` around `p` and stays within radius `r₂` of `p`. -/
noncomputable def Encloses {m : ℕ} (F : Finset (Face m)) (p : Vert m) (r₁ r₂ : ℕ) : Prop :=
  (∀ f : Face m, (∃ v ∈ faceVerts f, hdist p v ≤ r₁) → f ∈ F) ∧
    ∀ f ∈ F, ∀ v ∈ faceVerts f, hdist p v ≤ r₂

/-- Charge measurement `Tr[W_F σ]`, `σ = Ñ ρ Ñ†`. -/
noncomputable def chargeExp (F : Finset (Face m)) (Nt : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) :
    ℂ :=
  (loopStab d k m F * (Nt * rho d k m * Ntᴴ)).trace

/-- The T-junction spin `θ(N₁, N₂, N₃) = Tr[N₃† N₂† N₁† N₃ N₂ N₁ ρ]` (eq. (104)). -/
noncomputable def tJunctionSpin (N₁ N₂ N₃ : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) : ℂ :=
  (N₃ᴴ * N₂ᴴ * N₁ᴴ * N₃ * N₂ * N₁ * rho d k m).trace

/-- The corridor of the `j`-th arm of a T-junction around the face `f₀`: the ball of radius `c`
around the junction point `p₀` together with the sector `σ` of `f₀`. -/
noncomputable def tCorridor {m : ℕ} (f₀ : Face m) (p₀ : Vert m) (c : ℕ) (σ : Fin 3) :
    Finset (Vert m) :=
  ball p₀ c ∪ Finset.univ.filter fun v => sector3 f₀ v = σ

end ManyBodyChirality


