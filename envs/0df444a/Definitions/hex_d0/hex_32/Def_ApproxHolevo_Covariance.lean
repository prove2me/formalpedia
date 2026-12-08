-- Prove2me | Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance
-- name    : ApproxHolevo_Covariance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:30.251586+00:00
-- url     : https://prove2.me/theorems/d0322623-a9e1-574b-b23c-f58c3815f69e
-- title:
--   Covariance, twirled channels, unitary 1- and 2-designs, Pauli and Clifford groups, covariance parameter (Definition III.4)
-- statement:
--   - $\mathcal N:A\to B$ is **covariant** with respect to $\{(U_A(g),V_B(g))\}_{g\in G}$ if $V_B(g)\mathcal N(X)V_B(g)^\dagger=\mathcal N(U_A(g)XU_A(g)^\dagger)$ for all $g$, $X$ (p. 3); jointly covariant channels are each covariant (p. 4). $\mathcal N^g=\mathcal V^{g\dagger}\circ\mathcal N\circ\mathcal U^g$.
--   - The **twirled channel** $\mathcal N_G=\frac1{|G|}\sum_gV_B(g)^\dagger\mathcal N(U_A(g)\cdot U_A(g)^\dagger)V_B(g)$ (p. 7).
--   - $\{U(g)\}$ is a **unitary 1-design** if $\frac1{|G|}\sum_gU(g)\rho U(g)^\dagger=\operatorname{Tr}(\rho)\pi_A$, $\pi_A=1_A/|A|$; a **unitary 2-design** if $\frac1{|G|}\sum_gU(g)\Lambda(U(g)^\dagger\cdot U(g))U(g)^\dagger=\int d\mu(U)\,U\Lambda(U^\dagger\cdot U)U^\dagger$ for every channel $\Lambda:A\to A$, $\mu$ the Haar measure on $U(H_A)$ (p. 6).
--   - The projective Pauli group $\mathbf P=\{1,X,Y,Z\}$; the Pauli twirl $\mathcal N_{\mathbf P}=\frac14\sum_{\sigma\in\mathbf P}\sigma^\dagger\mathcal N(\sigma\cdot\sigma^\dagger)\sigma$. The $n$-qubit Pauli strings $\mathbf P_n=\mathbf P^{\otimes n}$; the Clifford group $\mathbf C_n=\{U:U\mathbf P_nU^\dagger=\mathbf P_n\}$ (up to phases); the Heisenberg–Weyl operators $X^aZ^b$ on $\mathbb C^d$ ($X^aZ^b|j\rangle=e^{2\pi ibj/d}|j+a\bmod d\rangle$) and their Clifford group $\mathbf C^{HW}_d$ (pp. 7-8).
--   - **Definition III.4.** $\mathrm{cov}_G(\mathcal N)$, the smallest $\varepsilon\ge0$ with $\frac12\|\mathcal N-\mathcal N_G\|_\diamond\le\varepsilon$, i.e. $\frac12\|\mathcal N-\mathcal N_G\|_\diamond$.
--
--   **Formalization Note** The 1-design identity is stated with the factor $\operatorname{Tr}\rho$ (the paper prints $=\pi_A$ "for all $\rho_A\in B(H_A)$", which holds for states; the identity is linear in $\rho$). The Haar measure is any probability measure on the matrices carried by the unitary group and invariant under left multiplication by unitaries (it exists and is unique); integrals of matrices are entrywise. As printed, $\mathbf C_n$ and $\mathbf C^{HW}_d$ contain all phase multiples and are infinite; following footnote 1 the twirl averages over the group modulo phases, realised as the finite set of conjugation pairs $(U\cdot U^\dagger,U^\dagger\cdot U)$ (two unitaries give the same pair iff they differ by a phase), with `ncard` and `finsum`.
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, pp. 3-4, 6-8, Definition III.4 (p. 7), footnote 1

import Mathlib
import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels

/-!
# Covariance, twirling, unitary designs, Pauli and Clifford groups, covariance parameter

arXiv:1709.01111v3: covariance (p. 3), joint covariance (p. 4), unitary 1- and 2-designs (p. 6),
twirled channel and Definition III.4 (p. 7), the "projective" Pauli group, the Clifford group
`C_n` and the Clifford group `C^HW_d` of the Heisenberg–Weyl group (pp. 7-8, footnote 1).
-/

noncomputable section

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- `N : A → B` is covariant with respect to `{(U(g), V(g))}_{g ∈ G}` (p. 3):
`V(g) N(X) V(g)† = N(U(g) X U(g)†)` for all `g` and all operators `X`. Two channels are jointly
covariant (p. 4) when each is covariant with respect to the same pairs. -/
def IsCovariant {G A B : Type} (U : G → Matrix A A ℂ) (V : G → Matrix B B ℂ) [Fintype A]
    [Fintype B] (N : Matrix A A ℂ → Matrix B B ℂ) : Prop :=
  ∀ g X, V g * N X * (V g)ᴴ = N (U g * X * (U g)ᴴ)

/-- The rotated map `N^g = V(g)† ∘ N ∘ U(g)`, i.e. `X ↦ V(g)† N(U(g) X U(g)†) V(g)` (Lemma II.3,
p. 4). -/
def twistMap {G A B : Type} [Fintype A] [Fintype B] (U : G → Matrix A A ℂ)
    (V : G → Matrix B B ℂ) (N : Matrix A A ℂ → Matrix B B ℂ) (g : G) (X : Matrix A A ℂ) :
    Matrix B B ℂ :=
  (V g)ᴴ * N (U g * X * (U g)ᴴ) * V g

/-- The twirled channel `N_G = (1/|G|) ∑_g V(g)† N(U(g) · U(g)†) V(g)` (p. 7), for a finite
family of pairs of unitaries indexed by `G`. -/
def twirl {G A B : Type} [Fintype G] [Fintype A] [Fintype B] (U : G → Matrix A A ℂ)
    (V : G → Matrix B B ℂ) (N : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix A A ℂ) :
    Matrix B B ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g, (V g)ᴴ * N (U g * X * (U g)ᴴ) * V g

/-- `{U(g)}_{g ∈ G}` is a unitary 1-design (p. 6): `(1/|G|) ∑_g U(g) ρ U(g)† = Tr(ρ) π_A` for every
operator `ρ`, with `π_A = 1_A/|A|` (the printed "`= π_A` for all `ρ_A ∈ B(H_A)`" read with the
factor `Tr ρ`, i.e. `= π_A` on states). -/
def IsOneDesign {G A : Type} [Fintype G] [Fintype A] [DecidableEq A]
    (U : G → Matrix A A ℂ) : Prop :=
  ∀ ρ : Matrix A A ℂ, ((Fintype.card G : ℂ)⁻¹) • ∑ g, U g * ρ * (U g)ᴴ =
    (ρ.trace / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ)

/-- `μ` is the Haar probability measure `dμ(U)` on the unitary group `U(H_A)`, viewed as a
measure on the space of matrices `A → A → ℂ`: a probability measure carried by the unitary group
and invariant under left multiplication by every unitary. (Such a measure exists and is unique.) -/
def IsHaarUnitary {A : Type} [Fintype A] [DecidableEq A] (μ : Measure (A → A → ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ {U | Matrix.of U ∉ Matrix.unitaryGroup A ℂ} = 0 ∧
    ∀ W ∈ Matrix.unitaryGroup A ℂ, μ.map (fun U : A → A → ℂ => fun i j => (W * Matrix.of U) i j) = μ

/-- The entrywise integral `∫ f(U) dμ(U)` of a matrix-valued function of `U`. -/
def haarAvg {A B C : Type} (μ : Measure (A → A → ℂ)) (f : Matrix A A ℂ → Matrix B C ℂ) :
    Matrix B C ℂ :=
  Matrix.of fun i j => ∫ U, f (Matrix.of U) i j ∂μ

/-- `{U(g)}_{g ∈ G}` is a unitary 2-design (p. 6): for every quantum channel `Λ : A → A`,
`(1/|G|) ∑_g U(g) Λ(U(g)† · U(g)) U(g)† = ∫ dμ(U) U Λ(U† · U) U†` with `μ` the Haar measure. -/
def IsTwoDesign {G A : Type} [Fintype G] [Fintype A] [DecidableEq A]
    (U : G → Matrix A A ℂ) : Prop :=
  ∀ μ : Measure (A → A → ℂ), IsHaarUnitary μ →
    ∀ Λ : Matrix A A ℂ → Matrix A A ℂ, IsChannel Λ → ∀ X : Matrix A A ℂ,
      ((Fintype.card G : ℂ)⁻¹) • ∑ g, U g * Λ ((U g)ᴴ * X * U g) * (U g)ᴴ =
        haarAvg μ (fun W => W * Λ (Wᴴ * X * W) * Wᴴ)

/-- The "projective" Pauli group `P = {1, X, Y, Z}` (p. 7, footnote 1). -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli twirl `N_P = (1/4) ∑_{σ ∈ {1,X,Y,Z}} σ† N(σ · σ†) σ` of a qubit channel. -/
def twirlP (N : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  twirl pauli pauli N

/-- The `n`-qubit Pauli string `σ_{s_1} ⊗ ⋯ ⊗ σ_{s_n}` on `(ℂ²)^{⊗n} ≅ ℂ^{Fin n → Fin 2}`
(`P_n = P^{⊗n}`, p. 7). -/
def pauliStr (n : ℕ) (s : Fin n → Fin 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun i j => ∏ t, pauli (s t) (i t) (j t)

/-- The Heisenberg–Weyl operator `X^a Z^b` on `ℂ^d`: `X^a Z^b |j⟩ = ω^{bj} |j + a mod d⟩`,
`ω = e^{2πi/d}`. -/
def weyl (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) = ((j : ℕ) + (a : ℕ)) % d then
      Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) * (j : ℕ) : ℂ) / d) else 0

/-- `U` lies in the Clifford group `C_n = {U ∈ U(H_A) : U P_n U† = P_n}` (p. 7), `P_n` taken
projectively (up to phases, footnote 1): `U` is unitary and maps every Pauli string, under
conjugation, to a multiple of a Pauli string. -/
def IsCliffordN (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
    ∀ s, ∃ (c : ℂ) (s' : Fin n → Fin 4), U * pauliStr n s * Uᴴ = c • pauliStr n s'

/-- `U` lies in the Clifford group `C^HW_d` of the Heisenberg–Weyl group on `ℂ^d` (p. 8): `U` is
unitary and maps every `X^a Z^b`, under conjugation, to a multiple of some `X^{a'} Z^{b'}`. -/
def IsCliffordHW (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    ∀ a b, ∃ (c : ℂ) (a' b' : Fin d), U * weyl d a b * Uᴴ = c • weyl d a' b'

/-- The pairs `(U · U†, U† · U)` of conjugation maps of the unitaries `U` with property `P`.
Two unitaries give the same pair iff they differ by a global phase, so for the Clifford groups
this set is in bijection with the finite projective group (the group modulo phases, footnote 1). -/
def adPairs {A : Type} [Fintype A] (P : Matrix A A ℂ → Prop) :
    Set ((Matrix A A ℂ → Matrix A A ℂ) × (Matrix A A ℂ → Matrix A A ℂ)) :=
  {q | ∃ U, P U ∧ q = (fun X => U * X * Uᴴ, fun Y => Uᴴ * Y * U)}

/-- The twirl over a projective unitary group, same representation on input and output:
`N_G = (1/|G|) ∑_{[U] ∈ G} U† N(U · U†) U`, the average over the (finite) group modulo phases;
conjugation does not depend on the phase of the representative. -/
def projTwirl {A : Type} [Fintype A] (P : Matrix A A ℂ → Prop)
    (N : Matrix A A ℂ → Matrix A A ℂ) (X : Matrix A A ℂ) : Matrix A A ℂ :=
  (((adPairs P).ncard : ℂ)⁻¹) • ∑ᶠ q ∈ adPairs P, q.2 (N (q.1 X))

/-- The Clifford twirl `N_{C_n}` of an `n`-qubit channel. -/
def twirlC (n : ℕ) (N : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  projTwirl (IsCliffordN n) N

/-- The twirl `N_{C^HW_d}` of a qudit channel over the Heisenberg–Weyl Clifford group. -/
def twirlHW (d : ℕ) (N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ :=
  projTwirl (IsCliffordHW d) N

/-- **Definition III.4.** The covariance parameter `cov_G(N)`, the smallest `ε ≥ 0` with
`½‖N − N_G‖⋄ ≤ ε`, i.e. `½‖N − N_G‖⋄` itself, for a twirled channel `NG = N_G`. -/
def covParam {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N NG : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  (1 / 2 : ℝ) * dnorm (N - NG)

end ApproxHolevo


