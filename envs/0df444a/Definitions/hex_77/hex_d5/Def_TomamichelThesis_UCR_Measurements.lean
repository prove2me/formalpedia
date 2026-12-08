-- Prove2me | Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements
-- name    : TomamichelThesis_UCR_Measurements
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:53.567677+00:00
-- url     : https://prove2.me/theorems/77d54251-3233-56b2-bdc4-5f05f11c2bf3
-- title:
--   POVMs, projective measurements, the overlap c, the effective overlap c*, the K-overlaps c_K and c*_K, and the post-measurement states (7.6), (7.7), (7.16), (7.17), (7.39), (7.40)
-- statement:
--   A tripartite operator $\rho_{ABC}$ is indexed by `(a × b) × c`; $\sum_x|x\rangle\langle x|\otimes\omega_x$ is `cqState ω`.
--
--   * **POVM** (Definition 2.3, p. 40): $\{M_x\}$ with $M_x\ge0$ and $\sum_xM_x=1_A$; **projective measurement**: a POVM with $M_x^2=M_x$; $\mathcal X$ and $\mathcal K$ **commute** if $M_xP^k=P^kM_x$ for all $x,k$ (p. 112).
--   * **Overlap** (Definition 7.1, p. 109): $c(\mathcal X,\mathcal Y)=\max_{x,y}\|\sqrt{M_x}\sqrt{N_y}\|_\infty^2$.
--   * **Effective overlap** (Definition 7.2, p. 112): $c^*(\rho_A,\mathcal X,\mathcal Y)=\min_{\mathcal K}\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|P^k\sum_yN_yM_xN_y\|_\infty$ over all projective measurements $\mathcal K=\{P^k\}$ (any finite outcome set) commuting with $\mathcal X$ and $\mathcal Y$ (written as an infimum, which is attained).
--   * **$\mathcal K$-overlaps** (Theorem 7.2, p. 114): $c_{\mathcal K}=\max_{k,x,y}\|\sqrt{M_x}P^k\sqrt{N_y}\|_\infty^2$ (squared as in Definition 7.1; the page prints no square, see Theorem 7.2's differences) and $c^*_{\mathcal K}=\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|\sum_yP^kN_yP^kM_xP^kN_yP^k\|_\infty$.
--   * **Post-measurement states**: $\rho_{XB}=\sum_x|x\rangle\langle x|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}\rho\sqrt{M_x})$, $\rho_{YC}=\sum_y|y\rangle\langle y|\otimes\operatorname{tr}_{AB}(\sqrt{N_y}\rho\sqrt{N_y})$ (marginals of (7.6), (7.7)); $\rho_{XKB}=\sum_{x,k}|x\rangle\langle x|\otimes|k\rangle\langle k|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}P^k\rho P^k\sqrt{M_x})$ and $\rho_{YKC}$ likewise with $\operatorname{tr}_{AB}$ ((7.16), (7.17)); for bipartite $\rho_{AB}$, $\rho_{A'YB}=\sum_y|y\rangle\langle y|\otimes\sqrt{N_y}\rho_{AB}\sqrt{N_y}$ (7.40) regrouped as $A'(YB)$, and its marginals $\rho_{XB}$, $\rho_{YB}$ from (7.39), (7.40).
--   * $\Pi_{AC}\otimes1_B$ on $\mathcal H_{ABC}$ for an operator $\Pi_{AC}$ on $\mathcal H_{AC}$.
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Definition 2.3 (p. 40), Eqs. (7.6)–(7.7) and Definition 7.1 (p. 109), Definition 7.2 (p. 112), Eqs. (7.16)–(7.17) (p. 113), Theorem 7.2 (p. 114), Eqs. (7.39)–(7.40) (p. 123)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-!
# POVMs, projective measurements, overlaps and the post-measurement states of Chapter 7

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Definition 2.3 (p. 40), Eqs. (7.6)–(7.7) and Definition 7.1 (p. 109), Definition 7.2 (p. 112),
Eqs. (7.16)–(7.17) (p. 113), the `K`-overlaps of Theorem 7.2 (p. 114), Eqs. (7.39)–(7.40)
(p. 123).

A tripartite operator `ρ_ABC` is indexed by `(a × b) × c`. A classical register `X` with outcome
set `x` is `ℂ^x`; `∑ₓ |x⟩⟨x| ⊗ ω_x` is `cqState ω`. The post-measurement states are written
directly in the grouping needed for the conditional entropies: `ρ_XB` on `X ⊗ B` (index `x × b`),
`ρ_XKB` on `X ⊗ (K ⊗ B)` (index `x × (κ × b)`), so that `H(X|B)` and `H(X|KB)` are the entropies of
these operators with the first factor as the measured system.
-/

/-- **Definition 2.3** (p. 40): a POVM `{M_x}` on `H_A`, `M_x ∈ P(H_A)` and `∑ₓ M_x = 1_A`. -/
def IsPOVM {a x : Type} [Fintype a] [DecidableEq a] [Fintype x] (M : x → Matrix a a ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

/-- A projective measurement (p. 40): a POVM whose elements are projectors, `M_x = M_x²`. -/
def IsProjMeas {a κ : Type} [Fintype a] [DecidableEq a] [Fintype κ] (P : κ → Matrix a a ℂ) :
    Prop :=
  IsPOVM P ∧ ∀ k, P k * P k = P k

/-- Two measurements commute (footnote 1, p. 112): `M_x P^k = P^k M_x` for all `x` and `k`. -/
def MeasCommute {a x κ : Type} [Fintype a] (M : x → Matrix a a ℂ) (P : κ → Matrix a a ℂ) :
    Prop :=
  ∀ i k, M i * P k = P k * M i

/-- `∑ₓ |x⟩⟨x| ⊗ ω_x` on `H_X ⊗ H`, index `x × n`. -/
def cqState {x n : Type} [DecidableEq x] (ω : x → Matrix n n ℂ) : Matrix (x × n) (x × n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then ω p.1 p.2 q.2 else 0

/-- `L ⊗ 1_B ⊗ 1_C` on `H_A ⊗ H_B ⊗ H_C` (index `(a × b) × c`). -/
def onA {a b c : Type} [DecidableEq b] [DecidableEq c] (L : Matrix a a ℂ) :
    Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  (L ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ)

/-- `(L ⊗ 1_BC) ρ_ABC (L ⊗ 1_BC)†`. -/
def conjA {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b] [DecidableEq c]
    (L : Matrix a a ℂ) (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  onA L * ρ * (onA L)ᴴ

/-- The marginal `ρ_A = tr_BC ρ_ABC`. -/
def margA {a b c : Type} [Fintype b] [Fintype c] (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix a a ℂ :=
  WildeQIT.partialTraceRight (WildeQIT.partialTraceRight ρ)

/-- The marginal `ρ_B = tr_AC ρ_ABC`. -/
def margB {a b c : Type} [Fintype a] [Fintype c] (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix b b ℂ :=
  WildeQIT.partialTraceLeft (WildeQIT.partialTraceRight ρ)

/-- The marginal `ρ_C = tr_AB ρ_ABC`. -/
def margC {a b c : Type} [Fintype a] [Fintype b] (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix c c ℂ :=
  WildeQIT.partialTraceLeft ρ

/-- **Definition 7.1** (p. 109): the overlap `c(X, Y) := max_{x,y} ‖√M_x √N_y‖∞²`. -/
noncomputable def overlap {a x y : Type} [Fintype a] [DecidableEq a]
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) : ℝ :=
  ⨆ i, ⨆ j, TomamichelThesis.MinMax.opNorm (TomamichelThesis.MinMax.msqrt (M i) * TomamichelThesis.MinMax.msqrt (N j)) ^ 2

/-- **Definition 7.2** (p. 112): the effective overlap of the measurement setup `{ρ_A, X, Y}`,
`c*(ρ_A, X, Y) := min_K ∑_k tr(P^k ρ) max_x ‖P^k ∑_y N_y M_x N_y‖∞`, the minimum over all
projective measurements `K = {P^k}` on `H_A` (any finite outcome set) that commute with both `X`
and `Y`; written as an infimum. -/
noncomputable def effOverlap {a x y : Type} [Fintype a] [DecidableEq a] [Fintype y]
    (ρA : Matrix a a ℂ) (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) : ℝ :=
  sInf {t : ℝ | ∃ (κ : Type) (_ : Fintype κ) (P : κ → Matrix a a ℂ), IsProjMeas P ∧
    MeasCommute M P ∧ MeasCommute N P ∧
    t = ∑ k, (P k * ρA).trace.re * ⨆ i, TomamichelThesis.MinMax.opNorm (P k * ∑ j, N j * M i * N j)}

/-- The `K`-overlap of Theorem 7.2 (p. 114), with the square of Definition 7.1:
`c_K := max_{k,x,y} ‖√M_x P^k √N_y‖∞²`. -/
noncomputable def kOverlap {a x y κ : Type} [Fintype a] [DecidableEq a]
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (P : κ → Matrix a a ℂ) : ℝ :=
  ⨆ k, ⨆ i, ⨆ j, TomamichelThesis.MinMax.opNorm (TomamichelThesis.MinMax.msqrt (M i) * P k * TomamichelThesis.MinMax.msqrt (N j)) ^ 2

/-- The effective `K`-overlap of Theorem 7.2 (p. 114), for `ρ_A` the marginal on `A`:
`c*_K := ∑_k tr(P^k ρ) max_x ‖∑_y P^k N_y P^k M_x P^k N_y P^k‖∞`. -/
noncomputable def effKOverlap {a x y κ : Type} [Fintype a] [DecidableEq a] [Fintype y]
    [Fintype κ] (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (P : κ → Matrix a a ℂ)
    (ρA : Matrix a a ℂ) : ℝ :=
  ∑ k, (P k * ρA).trace.re *
    ⨆ i, TomamichelThesis.MinMax.opNorm (∑ j, P k * N j * P k * M i * P k * N j * P k)

/-- **Eq. (7.6)** (p. 109), marginal on `XB`: `ρ_XB = ∑ₓ |x⟩⟨x| ⊗ tr_AC(√M_x ρ_ABC √M_x)`. -/
noncomputable def postXB {a b c x : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] [DecidableEq x] (M : x → Matrix a a ℂ)
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) : Matrix (x × b) (x × b) ℂ :=
  cqState fun i => margB (conjA (TomamichelThesis.MinMax.msqrt (M i)) ρ)

/-- **Eq. (7.7)** (p. 109), marginal on `YC`: `ρ_YC = ∑_y |y⟩⟨y| ⊗ tr_AB(√N_y ρ_ABC √N_y)`. -/
noncomputable def postYC {a b c y : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] [DecidableEq y] (N : y → Matrix a a ℂ)
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) : Matrix (y × c) (y × c) ℂ :=
  cqState fun j => margC (conjA (TomamichelThesis.MinMax.msqrt (N j)) ρ)

/-- **Eq. (7.16)** (p. 113): `ρ_XKB = ∑_{x,k} |x⟩⟨x| ⊗ |k⟩⟨k| ⊗ tr_AC(√M_x P^k ρ_ABC P^k √M_x)`,
on `X ⊗ (K ⊗ B)`. -/
noncomputable def postXKB {a b c x κ : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] [DecidableEq x] [DecidableEq κ] (M : x → Matrix a a ℂ)
    (P : κ → Matrix a a ℂ) (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (x × (κ × b)) (x × (κ × b)) ℂ :=
  cqState fun i => cqState fun k => margB (conjA (TomamichelThesis.MinMax.msqrt (M i) * P k) ρ)

/-- **Eq. (7.17)** (p. 113): `ρ_YKC = ∑_{y,k} |y⟩⟨y| ⊗ |k⟩⟨k| ⊗ tr_AB(√N_y P^k ρ_ABC P^k √N_y)`,
on `Y ⊗ (K ⊗ C)`. -/
noncomputable def postYKC {a b c y κ : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] [DecidableEq y] [DecidableEq κ] (N : y → Matrix a a ℂ)
    (P : κ → Matrix a a ℂ) (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (y × (κ × c)) (y × (κ × c)) ℂ :=
  cqState fun j => cqState fun k => margC (conjA (TomamichelThesis.MinMax.msqrt (N j) * P k) ρ)

/-- `(L ⊗ 1_B) ρ_AB (L ⊗ 1_B)†` for a bipartite `ρ_AB` (index `a × b`). -/
def conjA2 {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (L : Matrix a a ℂ)
    (ρ : Matrix (a × b) (a × b) ℂ) : Matrix (a × b) (a × b) ℂ :=
  (L ⊗ₖ (1 : Matrix b b ℂ)) * ρ * (L ⊗ₖ (1 : Matrix b b ℂ))ᴴ

/-- **Eq. (7.39)** (p. 123), marginal on `XB`: `ρ_XB = tr_{A′} ρ_{A′XB}
= ∑ₓ |x⟩⟨x| ⊗ tr_A(√M_x ρ_AB √M_x)`. -/
noncomputable def bipXB {a b x : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [DecidableEq x] (M : x → Matrix a a ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix (x × b) (x × b) ℂ :=
  cqState fun i => WildeQIT.partialTraceLeft (conjA2 (TomamichelThesis.MinMax.msqrt (M i)) ρ)

/-- **Eq. (7.40)** (p. 123) regrouped as `A′ ⊗ (Y ⊗ B)` (index `a × (y × b)`):
`ρ_{A′YB} = ∑_y |y⟩⟨y| ⊗ √N_y ρ_AB √N_y`, the entry at `((α, (y, β)), (α′, (y′, β′)))` being
`δ_{yy′} (√N_y ρ_AB √N_y)_{(α, β), (α′, β′)}`. -/
noncomputable def bipAYB {a b y : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [DecidableEq y] (N : y → Matrix a a ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix (a × (y × b)) (a × (y × b)) ℂ :=
  Matrix.of fun p q =>
    if p.2.1 = q.2.1 then conjA2 (TomamichelThesis.MinMax.msqrt (N p.2.1)) ρ (p.1, p.2.2) (q.1, q.2.2) else 0

/-- The marginal `ρ_YB = tr_{A′} ρ_{A′YB} = ∑_y |y⟩⟨y| ⊗ tr_A(√N_y ρ_AB √N_y)` of Eq. (7.40). -/
noncomputable def bipYB {a b y : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [DecidableEq y] (N : y → Matrix a a ℂ) (ρ : Matrix (a × b) (a × b) ℂ) :
    Matrix (y × b) (y × b) ℂ :=
  cqState fun j => WildeQIT.partialTraceLeft (conjA2 (TomamichelThesis.MinMax.msqrt (N j)) ρ)

/-- `Π_AC ⊗ 1_B` on `H_A ⊗ H_B ⊗ H_C` (index `(a × b) × c`) for an operator `Π_AC` on
`H_A ⊗ H_C` (index `a × c`). -/
def onAC {a b c : Type} [DecidableEq b] (Q : Matrix (a × c) (a × c) ℂ) :
    Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  Matrix.of fun p q => Q (p.1.1, p.2) (q.1.1, q.2) * (if p.1.2 = q.1.2 then 1 else 0)

end TomamichelThesis.UCR


