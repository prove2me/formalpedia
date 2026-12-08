-- Prove2me | Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
-- name    : DIQKDCollective_Attack
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:05.834469+00:00
-- url     : https://prove2.me/theorems/74bffe12-b5d5-58a7-8800-9f7892932d6f
-- title:
--   Device-independent attack: two-outcome POVMs, CHSH value $S$, QBER, Eve's conditional states and the symmetrized Holevo quantity $\chi(B_1:E)$
-- statement:
--   Alice's, Bob's and Eve's Hilbert spaces are $\mathbb C^a,\mathbb C^b,\mathbb C^e$ for finite types $a,b,e$ (the dimension is fixed by Eve and unknown to Alice and Bob); a tripartite operator lives on $\mathbb C^a\otimes\mathbb C^b\otimes\mathbb C^e$. A **density operator** is positive semidefinite with trace one.
--
--   * A **measurement with outcomes $\pm1$** is a two-outcome POVM $\{M_{+},M_{-}\}$: $M_\pm\succeq0$, $M_++M_-=I$ (`true` is $+1$, `false` is $-1$).
--   * $P(a=x,b=y)=\operatorname{Re}\operatorname{Tr}[\rho_{AB}(M_x\otimes N_y)]$, the **correlator** $\langle ab\rangle=\sum_{x,y=\pm1}xy\,P(a=x,b=y)$, and the **CHSH value** (1)
--   $$S=\langle a_1b_1\rangle+\langle a_1b_2\rangle+\langle a_2b_1\rangle-\langle a_2b_2\rangle .$$
--   The marginals are $\langle a\rangle=\sum_xx\operatorname{Re}\operatorname{Tr}[\rho_{AB}(M_x\otimes I)]$, $\langle b\rangle$ likewise, and the **QBER** is $Q=\mathrm{prob}(a_0\ne b_1)=P(+,-)+P(-,+)$. $\rho_{AB}=\operatorname{Tr}_E\rho_{ABE}$.
--   * Eve's unnormalized state given Bob's outcome $y$ is $\sigma_y=\operatorname{Tr}_{AB}[(I_A\otimes N_y\otimes I_E)\rho_{ABE}]$, and $\rho_{E|y}=\sigma_y/\operatorname{Tr}\sigma_y$. The (unsymmetrized) **Holevo quantity** is $\chi(B:E)=S(\sigma_++\sigma_-)-\sum_y\operatorname{Tr}\sigma_y\,S(\rho_{E|y})$.
--   * **Symmetrization** (p. 2; p. 3, Step 2). Alice and Bob flip their outcome bits on a publicly chosen, uniformly random half of the runs, and the flip bit $f$ is known to Eve. The recorded outcome $y$ comes from $(f=0,b=y)$ or $(f=1,b=-y)$, so Eve's system $E\otimes F$ given $y$ is
--   $$\bar\sigma_y=\tfrac12\,\sigma_y\otimes|0\rangle\langle0|_F+\tfrac12\,\sigma_{-y}\otimes|1\rangle\langle1|_F ,$$
--   of trace $\tfrac12$. The Holevo quantity after symmetrization is the paper's (2), $\chi(B_1:E)=S(\rho_E)-\frac12\sum_{b_1=\pm1}S(\rho_{E|b_1})$, for this state:
--   $$\chi_{\mathrm{sym}}(\rho_{ABE},N)=S(\bar\sigma_++\bar\sigma_-)-\sum_y\tfrac12\,S(2\bar\sigma_y).$$
--   * $S(\cdot)$ is the von Neumann entropy in bits.
--
--   **Formalization Note** A POVM is a function `Bool → Matrix n n ℂ` with validity as the separate predicate `IsPOVM2`; the outcome sign is `sgn`. The tripartite index order is `(a × b) × e`. `traceOutE` and `traceOutAB` are the partial traces. The entropy is the published `ShadowTomography.QuantumLB.vnEntropy` (bits). In `holevoChi` an outcome of probability $0$ contributes $0$: its weight $\operatorname{Tr}\sigma_y$ is $0$. In `chiSym` no division occurs: for a density operator each $2\bar\sigma_y$ has trace $1$. Eve holds the flip bit in `chiSym`, because the paper says the flip is public and known to Eve. `chiSym` equals the unsymmetrized $\chi$ plus $1-H(B_1)$, so the two agree when Bob's marginal is uniform.
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, p. 2, "The protocol", Eq. (1), "Eavesdropping", "Collective attacks", Eq. (2); p. 3, Step 2 (symmetrization)

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-!
# The device-independent attack: POVMs, CHSH value, QBER and Eve's Holevo quantity

Acín, Brunner, Gisin, Massar, Pironio, Scarani, *Device-independent security of quantum
cryptography against collective attacks*, arXiv:quant-ph/0702152v2, p. 2 ("The protocol",
Eq. (1); "Eavesdropping"; "Collective attacks", Eq. (2)); p. 3 (Step 2, symmetrization).

* Hilbert spaces are `ℂ^a` for finite types `a`; operators are `Matrix a a ℂ`. A tripartite
  operator on `H_A ⊗ H_B ⊗ H_E` is indexed by `(a × b) × e` (Alice, Bob, Eve).
* A measurement with outcomes `±1` is a two-outcome POVM `M : Bool → Matrix a a ℂ`; the
  outcome `true` is `+1`, `false` is `−1` (`sgn`). Its observable is `M true − M false`.
* Probabilities: `P(a = x, b = y) = Re Tr[ρ_AB (M x ⊗ N y)]`; correlators
  `⟨a b⟩ = Σ_{x,y} x·y·P(x, y)`; the CHSH value (1) is
  `S = ⟨a₁b₁⟩ + ⟨a₁b₂⟩ + ⟨a₂b₁⟩ − ⟨a₂b₂⟩`; the QBER is `Q = prob(a₀ ≠ b₁)`.
* Eve's unnormalized state given Bob's outcome `y` is `σ_y = Tr_AB[(I_A ⊗ N_y ⊗ I_E) ρ_ABE]`.
* **Symmetrization** (p. 2; p. 3, Step 2): on a public, uniformly random half of the runs
  Alice and Bob flip their outcome bits; the flip bit `f` is known to Eve. The recorded outcome
  `y` comes from `(f = 0, b = y)` or `(f = 1, b = −y)`, so Eve's system `E ⊗ F` given `y` is
  `σ̄_y = ½ σ_y ⊗ |0⟩⟨0| + ½ σ_{−y} ⊗ |1⟩⟨1|`, of trace `½` for a normalized `ρ_ABE`.
  The paper's `χ(B₁ : E) = S(ρ_E) − ½ Σ_{b₁} S(ρ_{E|b₁})` (Eq. (2)) applied to this state is
  `chiSym ρ N = S(σ̄₊ + σ̄₋) − Σ_y ½ S(2 σ̄_y)`.
* Entropies are von Neumann entropies in bits (`ShadowTomography.QuantumLB.vnEntropy`).
-/

/-- A measurement with outcomes `±1` on `ℂ^n`: the effect `M true` belongs to outcome `+1`
and `M false` to outcome `−1`. Validity is the predicate `IsPOVM2`. -/
abbrev POVM2 (n : Type) := Bool → Matrix n n ℂ

/-- `M` is a two-outcome POVM: both effects are positive semidefinite and they sum to `I`. -/
def IsPOVM2 {n : Type} [Fintype n] [DecidableEq n] (M : POVM2 n) : Prop :=
  (∀ y, (M y).PosSemidef) ∧ M true + M false = 1

/-- `ρ` is a density operator: positive semidefinite with trace one. -/
def IsDensity {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The outcome label: `true ↦ +1`, `false ↦ −1`. -/
def sgn (y : Bool) : ℝ := if y then 1 else -1

/-- Partial trace over the second (Eve's) factor: `(Tr_E ρ)_{ij} = Σ_k ρ_{(i,k),(j,k)}`. -/
def traceOutE {m e : Type} [Fintype e] (ρ : Matrix (m × e) (m × e) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ k, ρ (i, k) (j, k)

/-- Partial trace over the first (Alice's and Bob's) factor:
`(Tr_AB ρ)_{ij} = Σ_k ρ_{(k,i),(k,j)}`. -/
def traceOutAB {m e : Type} [Fintype m] (ρ : Matrix (m × e) (m × e) ℂ) : Matrix e e ℂ :=
  fun i j => ∑ k, ρ (k, i) (k, j)

/-- `P(a = x, b = y) = Re Tr[ρ_AB (M_x ⊗ N_y)]` for Alice's POVM `M` and Bob's POVM `N`. -/
noncomputable def jointProb {a b : Type} [Fintype a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (M : POVM2 a) (N : POVM2 b) (x y : Bool) : ℝ :=
  (ρ * (M x ⊗ₖ N y)).trace.re

/-- The correlator `⟨a b⟩ = Σ_{x,y ∈ {±1}} x · y · P(a = x, b = y)`. -/
noncomputable def corr {a b : Type} [Fintype a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (M : POVM2 a) (N : POVM2 b) : ℝ :=
  ∑ x, ∑ y, sgn x * sgn y * jointProb ρ M N x y

/-- Eq. (1): the CHSH value `S = ⟨a₁b₁⟩ + ⟨a₁b₂⟩ + ⟨a₂b₁⟩ − ⟨a₂b₂⟩`. -/
noncomputable def chsh {a b : Type} [Fintype a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (A₁ A₂ : POVM2 a) (B₁ B₂ : POVM2 b) : ℝ :=
  corr ρ A₁ B₁ + corr ρ A₁ B₂ + corr ρ A₂ B₁ - corr ρ A₂ B₂

/-- Alice's marginal `⟨a⟩ = Σ_x x · Re Tr[ρ_AB (M_x ⊗ I)]`. -/
noncomputable def marginalA {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (M : POVM2 a) : ℝ :=
  ∑ x, sgn x * (ρ * (M x ⊗ₖ (1 : Matrix b b ℂ))).trace.re

/-- Bob's marginal `⟨b⟩ = Σ_y y · Re Tr[ρ_AB (I ⊗ N_y)]`. -/
noncomputable def marginalB {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (N : POVM2 b) : ℝ :=
  ∑ y, sgn y * (ρ * ((1 : Matrix a a ℂ) ⊗ₖ N y)).trace.re

/-- The QBER `Q = prob(a₀ ≠ b₁) = P(+1, −1) + P(−1, +1)` (p. 2). -/
noncomputable def qber {a b : Type} [Fintype a] [Fintype b]
    (ρ : Matrix (a × b) (a × b) ℂ) (A₀ : POVM2 a) (B₁ : POVM2 b) : ℝ :=
  jointProb ρ A₀ B₁ true false + jointProb ρ A₀ B₁ false true

/-- Eve's unnormalized conditional state given Bob's outcome `y`:
`σ_y = Tr_AB[(I_A ⊗ N_y ⊗ I_E) ρ_ABE]`; its trace is `P(b = y)`. -/
noncomputable def eveBranch {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype e] [DecidableEq e]
    (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (N : POVM2 b) (y : Bool) : Matrix e e ℂ :=
  traceOutAB ((((1 : Matrix a a ℂ) ⊗ₖ N y) ⊗ₖ (1 : Matrix e e ℂ)) * ρ)

/-- Eve's normalized conditional state `ρ_{E|y} = σ_y / Tr σ_y`. (Used only where
`Tr σ_y = ½`.) -/
noncomputable def eveCond {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype e] [DecidableEq e]
    (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (N : POVM2 b) (y : Bool) : Matrix e e ℂ :=
  (((eveBranch ρ N y).trace.re : ℝ) : ℂ)⁻¹ • eveBranch ρ N y

/-- The Holevo quantity between Bob's outcome and Eve **without** symmetrization:
`χ(B : E) = S(σ₊ + σ₋) − Σ_y Tr σ_y · S(σ_y / Tr σ_y)` (an outcome of probability `0`
contributes `0`). -/
noncomputable def holevoChi {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype e] [DecidableEq e]
    (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (N : POVM2 b) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy (eveBranch ρ N true + eveBranch ρ N false) -
    ∑ y, (eveBranch ρ N y).trace.re *
      ShadowTomography.QuantumLB.vnEntropy (eveCond ρ N y)

/-- The projector `|f⟩⟨f|` of the classical flip bit `f ∈ {false = 0, true = 1}`. -/
def flipProj (f : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun f' => if f' = f then 1 else 0)

/-- Eve's (unnormalized) state on `E ⊗ F` given the *recorded* (symmetrized) outcome `y`:
`σ̄_y = ½ σ_y ⊗ |0⟩⟨0|_F + ½ σ_{−y} ⊗ |1⟩⟨1|_F` (the bit is flipped iff `f = 1`). -/
noncomputable def symBranch {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype e] [DecidableEq e]
    (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (N : POVM2 b) (y : Bool) :
    Matrix (e × Bool) (e × Bool) ℂ :=
  (1 / 2 : ℂ) • (eveBranch ρ N y ⊗ₖ flipProj false) +
    (1 / 2 : ℂ) • (eveBranch ρ N (!y) ⊗ₖ flipProj true)

/-- The Holevo quantity `χ(B₁ : E)` **after symmetrization of the marginals** (Eq. (2) applied
to the symmetrized state; Eve holds `E` and the public flip bit `F`):
`χ = S(σ̄₊ + σ̄₋) − Σ_y ½ · S(2 σ̄_y)`, entropies in bits. -/
noncomputable def chiSym {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [Fintype e] [DecidableEq e]
    (ρ : Matrix ((a × b) × e) ((a × b) × e) ℂ) (N : POVM2 b) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy (symBranch ρ N true + symBranch ρ N false) -
    ∑ y, (1 / 2 : ℝ) * ShadowTomography.QuantumLB.vnEntropy ((2 : ℂ) • symBranch ρ N y)

end DIQKDCollective


