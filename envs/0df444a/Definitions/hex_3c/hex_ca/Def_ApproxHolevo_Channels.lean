-- Prove2me | Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
-- name    : ApproxHolevo_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:48.158403+00:00
-- url     : https://prove2.me/theorems/3ccafa4a-fd85-5cdd-bee5-dca583aa9059
-- title:
--   Quantum states and channels, Choi operator, Stinespring dilations, tensor powers, trace and diamond norms, $g(\varepsilon)$
-- statement:
--   All Hilbert spaces are finite dimensional; an operator on $H_A$ is a complex matrix indexed by a finite set $A$, $|A|=\dim H_A$. Logarithms are base 2.
--
--   - A **state** is $\rho\ge0$ with $\operatorname{Tr}\rho=1$; a **pure state** is $|v\rangle\langle v|$ for a unit vector $v$; a probability vector is $p\ge0$ with $\sum_xp_x=1$.
--   - A **quantum channel** $\mathcal N:A\to B$ is a linear, completely positive, trace-preserving map, written in Kraus form $\mathcal N(X)=\sum_iK_iXK_i^\dagger$ with $\sum_iK_i^\dagger K_i=1_A$.
--   - $(\mathrm{id}_R\otimes\Phi)(X)=\sum_{r,r'}|r\rangle\langle r'|\otimes\Phi(X_{rr'})$ (reference first; $\mathcal N_{A\to B}(\rho_{RA})$).
--   - The **Choi operator** (Eq. (1)) $\mathcal N_{AB}=(\mathrm{id}_A\otimes\mathcal N)(\gamma_{AA'})=\sum_{i,j}|i\rangle\langle j|\otimes\mathcal N(|i\rangle\langle j|)$ with the unnormalized $|\gamma\rangle=\sum_i|i\rangle|i\rangle$; conversely the map with Choi operator $J$ is $X\mapsto\sum_{a,a'}X_{aa'}J_{(a,\cdot),(a',\cdot)}$.
--   - Partial traces $\operatorname{Tr}_P,\operatorname{Tr}_Q$ and the partial transpose $Z^{T_Q}$ on $P\otimes Q$.
--   - A **Stinespring dilation** of $\mathcal N$ is an isometry $V:A\to B\otimes E$ ($V^\dagger V=1_A$) with $\mathcal N(\rho)=\operatorname{Tr}_E(V\rho V^\dagger)$; the **complementary channel** is $\mathcal N^c(\rho)=\operatorname{Tr}_B(V\rho V^\dagger)$.
--   - The tensor power $\mathcal N^{\otimes n}$ on $H_A^{\otimes n}$ and the tensor product $\mathcal N\otimes\mathcal M$, on all (also entangled) inputs, as the linear maps with $\mathcal N^{\otimes n}(X_1\otimes\cdots\otimes X_n)=\mathcal N(X_1)\otimes\cdots\otimes\mathcal N(X_n)$.
--   - The **trace norm** $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$ and the (unhalved) **diamond norm** $\|\Phi\|_\diamond=\max_{X_{A'A}\neq0}\|(\mathrm{id}_{A'}\otimes\Phi)(X)\|_1/\|X\|_1$, $A'\cong A$ (p. 3). Closeness of channels is always $\tfrac12\|\mathcal N-\mathcal M\|_\diamond$.
--   - $g(\varepsilon)=(1+\varepsilon)\log(1+\varepsilon)-\varepsilon\log\varepsilon$ (Eq. (8)), $0\log0=0$.
--   - The maximally entangled state $\Phi=|\Phi\rangle\langle\Phi|$, $|\Phi\rangle=|A|^{-1/2}\sum_i|i\rangle|i\rangle$.
--
--   **Formalization Note** Maps are functions on matrices; channels are characterised by a Kraus form, equivalent to linear CPTP by Choi's theorem. The diamond norm is a real `sSup` of the ratios over nonzero $X$; for a linear map it is bounded and attained, so it is the paper's maximum. $g$ is defined by formula (8) on all reals; it is used at $\varepsilon\in[0,1]$ and at $\sqrt{2\varepsilon}\in[0,\sqrt2]$ (Theorem III.16).
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Section II A-B, Eq. (1), p. 3; Eq. (8), p. 6

import Mathlib

/-!
# Quantum states and channels, Choi operator, Stinespring dilations, trace and diamond norms, `g`

F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, *Approaches for approximate additivity of the Holevo
information of quantum channels*, arXiv:1709.01111v3, Section II (p. 3, Eq. (1)), Eq. (8) (p. 6).

All Hilbert spaces are finite dimensional: an operator on `H_A` is a complex matrix indexed by a
finite type `A` (`|A| = Fintype.card A`). A map `A → B` is a function
`Matrix A A ℂ → Matrix B B ℂ`. Logarithms are base 2.
-/

noncomputable section

namespace ApproxHolevo

open Matrix
open scoped ComplexOrder

/-- `ρ` is a quantum state (density operator): `ρ ≥ 0` and `Tr ρ = 1` (p. 3). -/
def IsState {H : Type} [Fintype H] (ρ : Matrix H H ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- `φ` is a pure state: `φ = |v⟩⟨v|` for a unit vector `v` (p. 3). -/
def IsPureState {H : Type} [Fintype H] (φ : Matrix H H ℂ) : Prop :=
  ∃ v : H → ℂ, ∑ i, ‖v i‖ ^ 2 = 1 ∧ φ = Matrix.vecMulVec v (star v)

/-- `p` is a probability vector on the finite set `X`. -/
def IsProbVec {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- `N : A → B` is a quantum channel (linear, completely positive, trace preserving, p. 3),
in Kraus form: `N(X) = ∑ᵢ Kᵢ X Kᵢ†` with `∑ᵢ Kᵢ† Kᵢ = 1_A` (equivalent by Choi's theorem). -/
def IsChannel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (N : Matrix A A ℂ → Matrix B B ℂ) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix B A ℂ),
    ∑ i, (K i)ᴴ * K i = 1 ∧ ∀ X, N X = ∑ i, K i * X * (K i)ᴴ

/-- `(id_R ⊗ Φ)(X)` for an operator `X` on `R ⊗ A` (reference first, as in `N_{A→B}(ρ_{RA})`,
p. 3): the block formula `∑_{r,r'} |r⟩⟨r'| ⊗ Φ(X_{rr'})`. -/
def idTensor {R A B : Type} (Φ : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix (R × A) (R × A) ℂ) :
    Matrix (R × B) (R × B) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun a a' => X (p.1, a) (q.1, a')) p.2 q.2

/-- The Choi operator `N_{AB} = (id_A ⊗ N)(γ_{AA'})` with the unnormalized maximally entangled
vector `|γ⟩ = ∑ᵢ |i⟩|i⟩` of Eq. (1): `N_{AB} = ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|)`. -/
def choi {A B : Type} [DecidableEq A] (Φ : Matrix A A ℂ → Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

/-- The map with Choi operator `J` (inverse of `choi` on linear maps):
`Φ_J(X) = ∑_{a,a'} X_{aa'} J_{(a,·),(a',·)}`. -/
def choiToMap {A B : Type} [Fintype A] (J : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) :
    Matrix B B ℂ :=
  Matrix.of fun b b' => ∑ a, ∑ a', X a a' * J (a, b) (a', b')

/-- Partial trace over the first factor: `Tr_P Z` for `Z` on `P ⊗ Q`. -/
def ptraceL {P Q : Type} [Fintype P] (Z : Matrix (P × Q) (P × Q) ℂ) : Matrix Q Q ℂ :=
  Matrix.of fun q q' => ∑ p, Z (p, q) (p, q')

/-- Partial trace over the second factor: `Tr_Q Z` for `Z` on `P ⊗ Q`. -/
def ptraceR {P Q : Type} [Fintype Q] (Z : Matrix (P × Q) (P × Q) ℂ) : Matrix P P ℂ :=
  Matrix.of fun p p' => ∑ q, Z (p, q) (p', q)

/-- Partial transpose on the second factor: `Z^{T_Q}` for `Z` on `P ⊗ Q`. -/
def ptransR {P Q : Type} (Z : Matrix (P × Q) (P × Q) ℂ) : Matrix (P × Q) (P × Q) ℂ :=
  Matrix.of fun p q => Z (p.1, q.2) (q.1, p.2)

/-- `V : H_A → H_B ⊗ H_E` is an isometry (`V†V = 1_A`). -/
def IsIsometry {A B E : Type} [Fintype B] [Fintype E] [DecidableEq A]
    (V : Matrix (B × E) A ℂ) : Prop :=
  Vᴴ * V = 1

/-- The channel `ρ ↦ Tr_E(V ρ V†)` of an isometry `V : A → B ⊗ E`. -/
def stineMap {A B E : Type} [Fintype A] [Fintype E] (V : Matrix (B × E) A ℂ)
    (X : Matrix A A ℂ) : Matrix B B ℂ :=
  ptraceR (V * X * Vᴴ)

/-- The complementary channel `N^c(ρ) = Tr_B(V ρ V†)` of the dilation `V` (p. 3). -/
def complMap {A B E : Type} [Fintype A] [Fintype B] (V : Matrix (B × E) A ℂ)
    (X : Matrix A A ℂ) : Matrix E E ℂ :=
  ptraceL (V * X * Vᴴ)

/-- `V : A → B ⊗ E` is a Stinespring dilation of `N`: an isometry with `N(ρ) = Tr_E(V ρ V†)`
for every operator `ρ` (p. 3). -/
def IsStinespring {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype E]
    (V : Matrix (B × E) A ℂ) (N : Matrix A A ℂ → Matrix B B ℂ) : Prop :=
  IsIsometry V ∧ ∀ X, N X = stineMap V X

/-- The `n`-fold tensor power `N^{⊗n}` on `H_A^{⊗n} ≅ ℂ^{A^n}` (all, also entangled, inputs):
`N^{⊗n}(X) = ∑_{a,a'} X_{aa'} ⨂_t N(|a_t⟩⟨a'_t|)`, the linear map with
`N^{⊗n}(X_1 ⊗ ⋯ ⊗ X_n) = N(X_1) ⊗ ⋯ ⊗ N(X_n)`. -/
def chanPow {A B : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (N : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix (Fin n → A) (Fin n → A) ℂ) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  Matrix.of fun i j => ∑ a, ∑ a', X a a' * ∏ t, N (Matrix.single (a t) (a' t) 1) (i t) (j t)

/-- The tensor product `N ⊗ M : A A' → B B'` of two maps (all inputs):
`(N ⊗ M)(X) = ∑ X_{(a,c),(a',c')} N(|a⟩⟨a'|) ⊗ M(|c⟩⟨c'|)`. -/
def chanTensor {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    (N : Matrix A A ℂ → Matrix B B ℂ) (M : Matrix A' A' ℂ → Matrix B' B' ℂ)
    (X : Matrix (A × A') (A × A') ℂ) : Matrix (B × B') (B × B') ℂ :=
  Matrix.of fun i j => ∑ p, ∑ q,
    X p q * (N (Matrix.single p.1 q.1 1) i.1 j.1 * M (Matrix.single p.2 q.2 1) i.2 j.2)

/-- The trace norm `‖X‖₁ = Tr √(X†X)`, the sum of the singular values of `X` (p. 3). -/
def traceNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The (unhalved) diamond norm of a map `Φ : A → B` (p. 3):
`‖Φ‖⋄ = max_{X_{A'A} ≠ 0} ‖(id_{A'} ⊗ Φ)(X)‖₁ / ‖X‖₁` with `A' ≅ A` (here `A' = A`).
For a linear `Φ` the set of ratios is bounded and, for `A` nonempty, nonempty, so the `sSup` is
the maximum. Closeness of channels is always measured by `½‖N − M‖⋄`. -/
def dnorm {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sSup {t : ℝ | ∃ X : Matrix (A × A) (A × A) ℂ, X ≠ 0 ∧
    t = traceNorm (idTensor Φ X) / traceNorm X}

/-- The function `g(ε) = (1 + ε) log(1 + ε) − ε log ε` of Eq. (8), base-2 logarithms
(`0 log 0 = 0` since `Real.logb 2 0 = 0`). -/
def g (ε : ℝ) : ℝ :=
  (1 + ε) * Real.logb 2 (1 + ε) - ε * Real.logb 2 ε

/-- The maximally entangled state `Φ = |Φ⟩⟨Φ|` on `A ⊗ A`, `|Φ⟩ = |A|^{-1/2} ∑ᵢ |i⟩|i⟩`
(Corollary II.5, p. 5). -/
def maxEnt (A : Type) [Fintype A] [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (Fintype.card A : ℂ)⁻¹ else 0

end ApproxHolevo


