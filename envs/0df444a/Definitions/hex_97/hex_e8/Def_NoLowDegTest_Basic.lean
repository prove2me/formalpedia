-- Prove2me | Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
-- name    : NoLowDegTest_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:44.222063+00:00
-- url     : https://prove2.me/theorems/97e8d700-99f0-51a8-84b3-8ec7eaa0a423
-- title:
--   Codeword phase states, the error model $\mathcal E^t_{n,q}$, $p^t_{\mathrm{decode}}$, $\rho^t_V$, code dephasing, syndrome projections, $\nu(\mathcal D)$, the trace norm and $\varepsilon$-testers
-- statement:
--   Let $q$ be a prime, $\mathbb F_q=\mathbb Z/q$, $\omega=e^{2\pi i/q}$ and $\omega^a=e^{2\pi i\,a/q}$ for $a\in\{0,\dots,q-1\}$. Codes of block length $n$ are $\mathbb F_q$-subspaces of $\mathbb F_q^\iota$ for a finite index set $\iota$ with $|\iota|=n$; the Hilbert space is $\mathbb C^\iota$ and $t$ copies are indexed by $\iota^t$.
--
--   - **Phase states** (Def. 1.2): $|\psi_x\rangle=n^{-1/2}\sum_i\omega^{x_i}|i\rangle$; $|\psi\rangle^{\otimes t}$ has entries $\prod_j\psi(a_j)$; $P_C=\{|\psi_c\rangle:c\in C\}$ (p. 12). $|+\rangle=n^{-1/2}\sum_i|i\rangle$.
--   - **Dual code** $C^\perp=\{y:\sum_ic_iy_i=0\ \forall c\in C\}$.
--   - **Error model** (Def. 2.4): $e_t=\delta_{a_1}+\dots+\delta_{a_t}$ with $a_j$ i.i.d. uniform on $\iota$ (coefficients add in $\mathbb F_q$); $\Pr[e_t=y]$ and $\Pr[Me_t=s]=\#\{a\in\iota^t:M e(a)=s\}/n^t$.
--   - **MAP decoding probability** (Def. 1.3, 3.1): $p^t_{\mathrm{decode}}(V)=\sum_s\max_{x:Px=s}\Pr[e_t=x]$ for a parity-check matrix $P$ of $V$; equivalently the sum over the cosets $x+V$ of $\max_{y\in x+V}\Pr[e_t=y]$.
--   - **Average codeword state** (Notation 1.4, Def. 2.5): $\rho^t_V=\mathbb E_{v\sim V}|\psi_v\rangle\langle\psi_v|^{\otimes t}$, $\rho^t_{\mathrm{all}}=\rho^t_{\mathbb F_q^n}$.
--   - **Code dephasing** (Def. 2.6): $\mathcal Z^t_V(\sigma)=\mathbb E_{v\sim V}(Z^v)^{\otimes t}\sigma(Z^{-v})^{\otimes t}$, $Z^v=\mathrm{diag}(\omega^{v_i})$.
--   - **Syndrome projections** (Lemma 2.9): for $M\in\mathbb F_q^{\ell\times n}$, $\Pi_s$ is the diagonal projection onto $\{(a_1,\dots,a_t):M(\sum_j\delta_{a_j})=s\}$; $M$ is a generator matrix of $V$ when its rows span $V$.
--   - **$\nu$** (Def. 2.2): $\nu(\mathcal D)=\tfrac12\||\sqrt{\mathcal D}\rangle\langle\sqrt{\mathcal D}|-\mathrm{diag}(\mathcal D)\|_1$; the conditional law $\mathcal E_s(x)=\Pr[e_t=x]\,\mathbf 1\{Gx=s\}/\Pr[Ge_t=s]$ (p. 11).
--   - **Trace norm** $\|A\|_1$ = sum of singular values (= sum of absolute eigenvalues for Hermitian $A$); $D_{\mathrm{tr}}(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$.
--   - **$\varepsilon$-tester** (Def. 2.1) for a set $\mathcal P$ of pure states using $k$ copies: an operator $0\le M\le I$ on $(\mathbb C^\iota)^{\otimes k}$ with $\langle\phi^{\otimes k}|M|\phi^{\otimes k}\rangle\ge 2/3$ for every $\phi\in\mathcal P$ and $\langle\psi^{\otimes k}|M|\psi^{\otimes k}\rangle\le 1/3$ for every unit $\psi$ with $1-|\langle\phi|\psi\rangle|^2\ge\varepsilon$ for all $\phi\in\mathcal P$ (infidelity distance).
--
--   **Formalization Note** $p^t_{\mathrm{decode}}(V)$ is written as $\sum_x(\max_{v\in V}\Pr[e_t=x+v])/|V|$, which sums each coset once and needs no choice of parity-check matrix. $\nu$ is used only for nonnegative $\mathcal D$. The definitions that sum over a code carry `[NeZero q]` (finiteness of $\mathbb F_q$); every statement assumes $q$ prime.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Definitions 1.2, 1.3, 2.1, 2.2, 2.4-2.6, 3.1, pp. 4-12

import Mathlib

set_option autoImplicit false

open Matrix ComplexOrder

/-!
Codeword phase states, the error model, average codeword states, code dephasing, the trace norm and
ε-testers of Alrabiah, Arunachalam, Grewal and Wright, *No low-degree tests for quantum states*
(arXiv:2608.00265v1), Sections 1.2, 2 and 3.1-3.2 (pp. 4-12).

A code of block length `n` is a submodule of `ι → ZMod q` for a finite index type `ι` (the paper's
`[n]`, `n = |ι|`); the Hilbert space is `ℂ^ι` and `t` copies live on the index type `Fin t → ι`.
-/

namespace NoLowDegTest

/-- `ω^a` for `a ∈ F_q = ZMod q`, with `ω = e^{2πi/q}` (Definition 1.2, p. 4): `exp(2πi·a.val/q)`. -/
noncomputable def omegaPow (q : ℕ) (a : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) / (q : ℂ)))

/-- The phase state `|ψ_x⟩ = n^{-1/2} ∑_i ω^{x_i} |i⟩` of `x ∈ F_q^ι`, `n = |ι|`
(Definition 1.2, p. 4; Definition 2.5, p. 9). -/
noncomputable def phaseState {ι : Type*} [Fintype ι] {q : ℕ} (x : ι → ZMod q) : ι → ℂ :=
  fun i => ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ) * omegaPow q (x i)

/-- The `t`-fold tensor power `|ψ⟩^{⊗t}` as a vector indexed by `Fin t → ι`. -/
def tensorPow {ι : Type*} (ψ : ι → ℂ) (t : ℕ) : (Fin t → ι) → ℂ :=
  fun a => ∏ j, ψ (a j)

/-- The rank-one operator `|v⟩⟨v|`. -/
def proj {κ : Type*} (v : κ → ℂ) : Matrix κ κ ℂ :=
  vecMulVec v (star v)

/-- A unit vector (pure state) of `ℂ^κ`. -/
def IsUnitVec {κ : Type*} [Fintype κ] (v : κ → ℂ) : Prop :=
  ∑ i, ‖v i‖ ^ 2 = 1

/-- The inner product `⟨φ|ψ⟩ = ∑_i conj(φ_i) ψ_i`. -/
def braket {κ : Type*} [Fintype κ] (φ ψ : κ → ℂ) : ℂ :=
  star φ ⬝ᵥ ψ

/-- The trace norm `‖A‖₁` (p. 8): the sum of the singular values of `A`, i.e. of the square roots of
the eigenvalues of `A†A`; for a Hermitian `A` this is the sum of the absolute eigenvalues. -/
noncomputable def traceNorm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) : ℝ :=
  ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The trace distance `D_tr(ρ, σ) = ½‖ρ − σ‖₁` (p. 7-8). -/
noncomputable def traceDist {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- The dual code `C^⊥ = {y : ∑_i c_i y_i = 0 for all c ∈ C}`. -/
def dualCode {ι : Type*} [Fintype ι] {q : ℕ} (C : Submodule (ZMod q) (ι → ZMod q)) :
    Submodule (ZMod q) (ι → ZMod q) where
  carrier := {y | ∀ c ∈ C, c ⬝ᵥ y = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp [dotProduct_add, ha c hc, hb c hc]
  zero_mem' := by
    intro c _
    simp
  smul_mem' := by
    intro r y hy c hc
    simp [dotProduct_smul, hy c hc]

/-- The error vector `e = δ_{a_1} + ⋯ + δ_{a_t}` of the index sequence `a ∈ [n]^t`
(Definition 2.4, p. 8): coefficients add in `F_q`, so a coordinate hit `q` times is `0`. -/
def errVec {ι : Type*} [DecidableEq ι] {q : ℕ} {t : ℕ} (a : Fin t → ι) : ι → ZMod q :=
  ∑ j, Pi.single (a j) 1

/-- The error model `E^t_{n,q}` (Definition 2.4, p. 8): `Pr[e_t = y]` for
`e_t = δ_{a_1} + ⋯ + δ_{a_t}`, `a_1, …, a_t` i.i.d. uniform on `ι`. -/
noncomputable def errorProb {ι : Type*} [Fintype ι] [DecidableEq ι] (q t : ℕ) (y : ι → ZMod q) :
    ℝ :=
  ((Finset.univ.filter fun a : Fin t → ι => (errVec a : ι → ZMod q) = y).card : ℝ) /
    (Fintype.card ι : ℝ) ^ t

/-- The syndrome law `Pr[M e_t = s]` for a matrix `M ∈ F_q^{ℓ×n}` and `e_t ∼ E^t_{n,q}`
(Proposition 2.10, p. 10; the law `S` of `G e_t`, p. 11). -/
noncomputable def synProb {ι ℓ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ℓ] {q : ℕ} (M : Matrix ℓ ι (ZMod q))
    (t : ℕ) (s : ℓ → ZMod q) : ℝ :=
  ((Finset.univ.filter fun a : Fin t → ι => M *ᵥ (errVec a : ι → ZMod q) = s).card : ℝ) /
    (Fintype.card ι : ℝ) ^ t

open Classical in
/-- The MAP success probability `p^t_decode(V)` of the linear code `V` against `e_t ∼ E^t_{n,q}`
(Definition 1.3, p. 5; Definition 3.1, p. 10): `∑_s max_{x : Px = s} Pr[e_t = x]` for a
parity-check matrix `P` of `V`. The syndrome classes `{x : Px = s}` are the cosets `x + V`, so this
is `∑_{cosets K of V} max_{y ∈ K} Pr[e_t = y]`, written here without choosing `P` as
`∑_x (max_{v ∈ V} Pr[e_t = x + v]) / |V|` (each coset is summed `|V|` times). -/
noncomputable def pDecode {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (t : ℕ)
    (V : Submodule (ZMod q) (ι → ZMod q)) : ℝ :=
  ∑ x : ι → ZMod q, (⨆ v : V, errorProb q t (x + (v : ι → ZMod q))) / (Nat.card V : ℝ)

open Classical in
/-- The average codeword state `ρ^t_V = E_{v∼V} |ψ_v⟩⟨ψ_v|^{⊗t}` (Notation 1.4, p. 5;
Definition 2.5, p. 9), on the index type `Fin t → ι`; `ρ^t_all = ρ^t_⊤`. -/
noncomputable def rho {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (V : Submodule (ZMod q) (ι → ZMod q))
    (t : ℕ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ((Nat.card V : ℂ)⁻¹) • ∑ v : V, proj (tensorPow (phaseState (v : ι → ZMod q)) t)

/-- `|+⟩ = n^{-1/2} ∑_i |i⟩` (p. 9). -/
noncomputable def plusState (ι : Type*) [Fintype ι] : ι → ℂ :=
  fun _ => ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ)

/-- `(Z^v)^{⊗t}`: the diagonal matrix with entries `∏_j ω^{v_{a_j}}` on `Fin t → ι`, where
`(Z^v)_{i,i} = ω^{v_i}` (p. 9). -/
noncomputable def Zt {ι : Type*} [DecidableEq ι] {q : ℕ} (v : ι → ZMod q) (t : ℕ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  diagonal fun a => ∏ j, omegaPow q (v (a j))

open Classical in
/-- The code dephasing channel `Z^t_V(σ) = E_{v∼V} (Z^v)^{⊗t} σ (Z^{−v})^{⊗t}` (Definition 2.6, p. 9),
on all `n^t × n^t` matrices. -/
noncomputable def dephase {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (V : Submodule (ZMod q) (ι → ZMod q))
    (t : ℕ) (σ : Matrix (Fin t → ι) (Fin t → ι) ℂ) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  ((Nat.card V : ℂ)⁻¹) • ∑ v : V, Zt (v : ι → ZMod q) t * σ * Zt (-(v : ι → ZMod q)) t

/-- The syndrome projection `Π^V_s` of Lemma 2.9 (p. 9) for the generator matrix `M`: the diagonal
0/1 projection onto `span{|a⟩ : a ∈ T^V_s}`, `T^V_s = {(a_1, …, a_t) : M(∑_j δ_{a_j}) = s}`. -/
noncomputable def synProj {ι ℓ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ℓ] {q : ℕ}
    (M : Matrix ℓ ι (ZMod q)) (t : ℕ) (s : ℓ → ZMod q) : Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  diagonal fun a => if M *ᵥ (errVec a : ι → ZMod q) = s then 1 else 0

/-- `M` is a generator matrix of `V`: its rows `M i ∈ F_q^ι` span `V`. -/
def IsGenMatrix {ι ℓ : Type*} {q : ℕ} (M : Matrix ℓ ι (ZMod q))
    (V : Submodule (ZMod q) (ι → ZMod q)) : Prop :=
  Submodule.span (ZMod q) (Set.range M) = V

/-- `|√D⟩ ⟨√D| − diag(D)` of Definition 2.2 (p. 8), for `D : X → ℝ`. -/
noncomputable def nuMatrix {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ) : Matrix X X ℂ :=
  vecMulVec (fun x => ((Real.sqrt (D x) : ℝ) : ℂ)) (fun x => ((Real.sqrt (D x) : ℝ) : ℂ)) -
    diagonal fun x => ((D x : ℝ) : ℂ)

/-- `ν(D) = ½‖|√D⟩⟨√D| − diag(D)‖₁` (Definition 2.2, p. 8). -/
noncomputable def nu {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ) : ℝ :=
  traceNorm (nuMatrix D) / 2

/-- The conditional law `E_s` of `e_t` given `G e_t = s` (p. 11):
`E_s(x) = Pr[e_t = x] · 1{Gx = s} / Pr[G e_t = s]`. Used only where `Pr[G e_t = s] > 0`. -/
noncomputable def condLaw {ι k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] {q : ℕ}
    (G : Matrix k ι (ZMod q)) (t : ℕ) (s : k → ZMod q) : (ι → ZMod q) → ℝ :=
  fun x => (if G *ᵥ x = s then errorProb q t x else 0) / synProb G t s

/-- The property `P_C = {|ψ_c⟩ : c ∈ C}` of `C`-codeword phase states (p. 12). -/
noncomputable def PC {ι : Type*} [Fintype ι] {q : ℕ} (C : Submodule (ZMod q) (ι → ZMod q)) :
    Set (ι → ℂ) :=
  {ψ | ∃ c ∈ C, ψ = phaseState c}

/-- An `ε`-tester for the set `P` of pure states using `k` copies (Definition 2.1, p. 8), with the
infidelity `1 − |⟨ψ|φ⟩|²` as distance: a two-outcome measurement `{M, I − M}` on `(ℂ^ι)^{⊗k}`
(`0 ≤ M ≤ I`) that accepts every `|ψ⟩ ∈ P` with probability `tr(M|ψ⟩⟨ψ|^{⊗k}) ≥ 2/3` and every pure
state `ε`-far from `P` (`1 − |⟨ψ|φ⟩|² ≥ ε` for every `φ ∈ P`) with probability `≤ 1/3`. -/
def IsTester {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Set (ι → ℂ)) (ε : ℝ) (k : ℕ)
    (M : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Prop :=
  M.PosSemidef ∧ (1 - M).PosSemidef ∧
    (∀ φ ∈ P, (2 : ℝ) / 3 ≤ (star (tensorPow φ k) ⬝ᵥ (M *ᵥ tensorPow φ k)).re) ∧
    ∀ ψ : ι → ℂ, IsUnitVec ψ → (∀ φ ∈ P, ε ≤ 1 - ‖braket φ ψ‖ ^ 2) →
      (star (tensorPow ψ k) ⬝ᵥ (M *ᵥ tensorPow ψ k)).re ≤ 1 / 3

end NoLowDegTest


