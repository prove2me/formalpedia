-- Prove2me | Definitions.hex_8d.hex_5f.Def_DupuisDecoupling_SideInfo_Coding
-- name    : DupuisDecoupling_SideInfo_Coding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:00.383793+00:00
-- url     : https://prove2.me/theorems/8d5ff14b-dde7-5f42-8c0c-01227e8aaba0
-- title:
--   Codes, achievable rate pairs and the entanglement-assisted capacity of a channel with side information at the transmitter
-- statement:
--   A channel with side information at the transmitter is $(\mathcal N^{A'S\to C},|\phi\rangle^{SS'})$ (§4.2, p. 57); $n$-fold systems are indexed by `Fin n → X`.
--
--   - `chanPow N n` is $\mathcal N^{\otimes n}$; `vecPow φ n` is $|\phi\rangle^{\otimes n}$.
--   - `encodedState φ E` is $\sigma^{R_nB_nA'^nS^n}=\mathcal E(\Phi^{R_nM_n}\otimes\Phi^{\tilde A_nB_n}\otimes(\phi^{SS'})^{\otimes n})$; `codeOutput N φ E D` is $(\mathcal D\circ\mathcal N^{\otimes n}\circ\mathcal E)(\cdots)$ on $R_nM_n$ and `codeError` its trace distance (unhalved) to $\Phi^{R_nM_n}$ (p. 58).
--   - `IsAchievable N φ Q E`: $E\ge0$ and there are CPTP encoders $\mathcal E_n^{M_n\tilde A_nS'^n\to A'^n}$ and decoders $\mathcal D_n^{C^nB_n\to M_n}$ for every $n$, $|M_n|=|R_n|=\lceil2^{nQ}\rceil$, $|\tilde A_n|=|B_n|=\lfloor2^{nE}\rfloor$, with error $\to0$ (p. 58). `IsEAAchievable N φ Q`: $(Q,E)$ achievable for some $E\ge0$.
--   - `eaCapacity N φ` is the supremum (in $[-\infty,\infty]$) of the EA-achievable rates.
--   - `chanOut N σ` $=\omega^{AC}=\mathcal N(\sigma^{AA'S})$; `margAS`, `margS` are $\sigma^{AS}$, $\sigma^S$; `sideInfoFormula N φ` $=\sup_\sigma\{\tfrac12I(A;C)_\omega-\tfrac12I(A;S)_\sigma\}$ over all $|A|=d\in\mathbb N$ and density operators $\sigma^{AA'S}$ with $\sigma^S=\phi^S$ (Theorem 4.5).
--   - `stageState N σ j` is $\omega(j)=(\mathcal N^{\otimes j}\otimes\mathbb I^{\otimes n-j})(\sigma)$ of (4.16), restricted to $R_nB_n$, the outputs $C_u$ of the first $j$ copies and the side-information systems $S_u$ of the others ($A'$ traced out there).
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, §4.2 pp. 57–58, Theorem 4.5 and its proof pp. 64–66

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8c.hex_8f.Def_DupuisDecoupling_SideInfo_Basic

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

set_option autoImplicit false

namespace DupuisDecoupling.SideInfo

/-!
# Codes, achievability and the entanglement-assisted capacity with side information

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, §4.2
(pp. 57–58), Theorem 4.1 (p. 58), Theorem 4.5 and its proof (pp. 64–66).

A **quantum channel with side information at the transmitter** `(N^{A′S→C}, |φ⟩^{SS′})` is a
linear map `N : L(A′ ⊗ S) → L(C)` together with a vector `φ` on `S ⊗ S′`; `n` uses act on
`(φ^{SS′})^{⊗n}` and Alice holds `S′ⁿ`. The `n`-fold systems `Xⁿ` are indexed by `Fin n → X`
(copy `i` is coordinate `i`).

A code of length `n` (p. 58) has an encoder `E_n^{M_n Ã_n S′ⁿ → A′ⁿ}` and a decoder
`D_n^{Cⁿ B_n → M_n}`, both CPTP, with `|M_n| = |R_n| = 2^{nQ}` and `|Ã_n| = |B_n| = 2^{nE}`; since
`2^{nQ}`, `2^{nE}` need not be integers we take `|M_n| = |R_n| = ⌈2^{nQ}⌉` and
`|Ã_n| = |B_n| = ⌊2^{nE}⌋` (`E ⩾ 0`). The error of the code is
`‖(D_n ∘ N^{⊗n} ∘ E_n)(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n} ⊗ (φ^{SS′})^{⊗n}) − Φ^{R_nM_n}‖₁`
(published `WildeQIT.traceNorm`, unhalved).
-/

/-- The `n`-fold tensor power `N^{⊗n}` of a map `N : L(X) → L(Y)`, as the linear extension of
`X₁ ⊗ ⋯ ⊗ Xₙ ↦ N(X₁) ⊗ ⋯ ⊗ N(Xₙ)` through matrix units:
`N^{⊗n}(Z)_{u v} = Σ_{x, y} Z_{x y} Π_i N(|x_i⟩⟨y_i|)_{u_i v_i}`. -/
noncomputable def chanPow {X Y : Type} [Fintype X] [DecidableEq X]
    (N : Matrix X X ℂ → Matrix Y Y ℂ) (n : ℕ) (Z : Matrix (Fin n → X) (Fin n → X) ℂ) :
    Matrix (Fin n → Y) (Fin n → Y) ℂ :=
  Matrix.of fun u v => ∑ x : Fin n → X, ∑ y : Fin n → X,
    Z x y * ∏ i, N (Matrix.single (x i) (y i) 1) (u i) (v i)

/-- The vector `|φ⟩^{⊗n}` on `(S ⊗ S′)ⁿ`: `φ^{⊗n}(x) = Π_i φ(x_i)`. -/
def vecPow {Z : Type} (φ : Z → ℂ) (n : ℕ) : (Fin n → Z) → ℂ :=
  fun x => ∏ i, φ (x i)

/-- The state `σ^{R_nB_nA′ⁿSⁿ} = E(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n} ⊗ (φ^{SS′})^{⊗n})` (p. 65), with
`|R_n| = |M_n| = m`, `|Ã_n| = |B_n| = k`, on `(R_n × B_n) × (A′ × S)ⁿ` (the `A′` and `S` parts of
copy `i` grouped in coordinate `i`). Each `submatrix` only regroups tensor factors. -/
noncomputable def encodedState {A' S S' : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] (φ : S × S' → ℂ) {n m k : ℕ}
    (E : Matrix ((Fin m × Fin k) × (Fin n → S')) ((Fin m × Fin k) × (Fin n → S')) ℂ →ₗ[ℂ]
      Matrix (Fin n → A') (Fin n → A') ℂ) :
    Matrix ((Fin m × Fin k) × (Fin n → A' × S)) ((Fin m × Fin k) × (Fin n → A' × S)) ℂ :=
  -- `Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n} ⊗ (φ^{SS′})^{⊗n}` on `((R × M) × (Ã × B)) × (S × S′)ⁿ`
  let X0 := (maxEnt m ⊗ₖ maxEnt k) ⊗ₖ DupuisDecoupling.Decoupling.proj (vecPow φ n)
  -- regroup as `((R × B) × Sⁿ) × ((M × Ã) × S′ⁿ)` and apply `E` to `M Ã S′ⁿ`
  let h1 : ((Fin m × Fin k) × (Fin n → S)) × ((Fin m × Fin k) × (Fin n → S')) →
      ((Fin m × Fin m) × (Fin k × Fin k)) × (Fin n → S × S') :=
    fun q => (((q.1.1.1, q.2.1.1), (q.2.1.2, q.1.1.2)), fun i => (q.1.2 i, q.2.2 i))
  let X1 := applySecond E (X0.submatrix h1 h1)
  -- regroup `((R × B) × Sⁿ) × A′ⁿ` as `(R × B) × (A′ × S)ⁿ`
  let h2 : (Fin m × Fin k) × (Fin n → A' × S) → ((Fin m × Fin k) × (Fin n → S)) × (Fin n → A') :=
    fun q => ((q.1, fun i => (q.2 i).2), fun i => (q.2 i).1)
  X1.submatrix h2 h2

/-- The output `(D ∘ N^{⊗n} ∘ E)(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n} ⊗ (φ^{SS′})^{⊗n})` on `R_n × M_n`
(p. 58): `N^{⊗n}` acts on `(A′ × S)ⁿ` of the encoded state, then `D` on `Cⁿ B_n`. -/
noncomputable def codeOutput {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (φ : S × S' → ℂ) {n m k : ℕ}
    (E : Matrix ((Fin m × Fin k) × (Fin n → S')) ((Fin m × Fin k) × (Fin n → S')) ℂ →ₗ[ℂ]
      Matrix (Fin n → A') (Fin n → A') ℂ)
    (D : Matrix ((Fin n → C) × Fin k) ((Fin n → C) × Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  -- `ω = N^{⊗n}(σ)` on `(R × B) × Cⁿ`
  let ω := applySecond (chanPow (⇑N) n) (encodedState φ E)
  -- regroup as `R × (Cⁿ × B)` and apply `D` to `Cⁿ B`
  let h3 : Fin m × ((Fin n → C) × Fin k) → (Fin m × Fin k) × (Fin n → C) :=
    fun q => ((q.1, q.2.2), q.2.1)
  applySecond D (ω.submatrix h3 h3)

/-- The error `‖(D ∘ N^{⊗n} ∘ E)(Φ^{R_nM_n} ⊗ Φ^{Ã_nB_n} ⊗ (φ^{SS′})^{⊗n}) − Φ^{R_nM_n}‖₁` of a
code (p. 58). -/
noncomputable def codeError {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (φ : S × S' → ℂ) {n m k : ℕ}
    (E : Matrix ((Fin m × Fin k) × (Fin n → S')) ((Fin m × Fin k) × (Fin n → S')) ℂ →ₗ[ℂ]
      Matrix (Fin n → A') (Fin n → A') ℂ)
    (D : Matrix ((Fin n → C) × Fin k) ((Fin n → C) × Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  WildeQIT.traceNorm (codeOutput N φ E D - maxEnt m)

/-- Message dimension `|M_n| = |R_n| = ⌈2^{nQ}⌉` (p. 58). -/
noncomputable def msgDim (Q : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) * Q)⌉₊

/-- Entanglement dimension `|Ã_n| = |B_n| = ⌊2^{nE}⌋` (p. 58). -/
noncomputable def entDim (E : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) * E)⌋₊

/-- **Achievable rate pair** (rate-limited entanglement assistance, p. 58): `(Q, E)` with
`E ⩾ 0` is achievable if there is a sequence of codes of every length `n`, with CPTP encoders
`E_n^{M_nÃ_nS′ⁿ→A′ⁿ}` and CPTP decoders `D_n^{CⁿB_n→M_n}`, `|M_n| = |R_n| = ⌈2^{nQ}⌉`,
`|Ã_n| = |B_n| = ⌊2^{nE}⌋`, whose error tends to `0`. -/
def IsAchievable {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (φ : S × S' → ℂ) (Q E : ℝ) : Prop :=
  0 ≤ E ∧
  ∃ (enc : ∀ n : ℕ,
      Matrix ((Fin (msgDim Q n) × Fin (entDim E n)) × (Fin n → S'))
        ((Fin (msgDim Q n) × Fin (entDim E n)) × (Fin n → S')) ℂ →ₗ[ℂ]
      Matrix (Fin n → A') (Fin n → A') ℂ)
    (dec : ∀ n : ℕ,
      Matrix ((Fin n → C) × Fin (entDim E n)) ((Fin n → C) × Fin (entDim E n)) ℂ →ₗ[ℂ]
      Matrix (Fin (msgDim Q n)) (Fin (msgDim Q n)) ℂ),
    (∀ n, IsCPTP (enc n) ∧ IsCPTP (dec n)) ∧
    Tendsto (fun n => codeError N φ (enc n) (dec n)) atTop (𝓝 0)

/-- **EA-achievable rate** (p. 58): `Q` is achievable for entanglement-assisted transmission if
`(Q, E)` is achievable for some `E ⩾ 0`. -/
def IsEAAchievable {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (φ : S × S' → ℂ) (Q : ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ IsAchievable N φ Q E

/-- The **entanglement-assisted quantum capacity** of `(N, φ)`: the supremum of the
EA-achievable rates (p. 58, Theorem 4.5), as an `EReal` supremum. -/
noncomputable def eaCapacity {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (φ : S × S' → ℂ) : EReal :=
  ⨆ (Q : ℝ) (_ : IsEAAchievable N φ Q), (Q : EReal)

/-- `ω^{AC} = N^{A′S→C}(σ^{AA′S})` (Theorems 4.1, 4.5) for `σ` on `(A × A′) × S`: `N` acts on
`A′S`, the identity on `A`. -/
noncomputable def chanOut {A A' S C : Type} [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype S] [DecidableEq S]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (σ : Matrix ((A × A') × S) ((A × A') × S) ℂ) :
    Matrix (A × C) (A × C) ℂ :=
  let r : A × (A' × S) → (A × A') × S := fun q => ((q.1, q.2.1), q.2.2)
  applySecond (⇑N) (σ.submatrix r r)

/-- The marginal `σ^{AS}` of `σ^{AA′S}` on `(A × A′) × S`. -/
def margAS {A A' S : Type} [Fintype A] [Fintype A'] [Fintype S] [DecidableEq A]
    [DecidableEq A'] [DecidableEq S] (σ : Matrix ((A × A') × S) ((A × A') × S) ℂ) :
    Matrix (A × S) (A × S) ℂ :=
  pmarg (fun p => (p.1.1, p.2)) (fun p => p.1.2) σ

/-- The marginal `σ^S` of `σ^{AA′S}` on `(A × A′) × S`. -/
def margS {A A' S : Type} [Fintype A] [Fintype A'] [Fintype S] [DecidableEq A]
    [DecidableEq A'] [DecidableEq S] (σ : Matrix ((A × A') × S) ((A × A') × S) ℂ) :
    Matrix S S ℂ :=
  pmarg (fun p => p.2) (fun p => p.1) σ

/-- The right-hand side of Theorem 4.5 (p. 64), `sup_σ {½ I(A;C)_ω − ½ I(A;S)_σ}`, over all
mixed states `σ^{AA′S}` with `σ^S = φ^S` (`φ^S = Tr_{S′} φ^{SS′}`) and `ω^{AC} = N(σ^{AA′S})`,
where `A` ranges over all finite dimensions `|A| = d` (`A = Fin d`); an `EReal` supremum. -/
noncomputable def sideInfoFormula {A' S S' C : Type} [Fintype A'] [DecidableEq A'] [Fintype S]
    [DecidableEq S] [Fintype S'] [DecidableEq S'] [Fintype C] [DecidableEq C]
    (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) (φ : S × S' → ℂ) : EReal :=
  ⨆ (d : ℕ) (σ : Matrix ((Fin d × A') × S) ((Fin d × A') × S) ℂ)
    (_ : WildeQIT.IsDensityOperator σ ∧ margS σ = QFairEx.ptraceRight (DupuisDecoupling.Decoupling.proj φ)),
    (((1 / 2 : ℝ) * mutualInfo (chanOut N σ) - (1 / 2 : ℝ) * mutualInfo (margAS σ) : ℝ) : EReal)

/-- The states `ω(j) = (N^{⊗j} ⊗ I^{⊗n−j})(σ)` of (4.16) (p. 66), restricted to the systems that
enter (4.17): for a state `σ` on `Y × (A′ × S)ⁿ` (`Y = R_nB_n`), the channel is applied to the
first `j` copies (`u < j`, outputs `C_u`) and `A′` is traced out on the others (`u ⩾ j`, kept
`S_u`), giving `ω(j)^{Y C^j S^n_{j+1}}` on `Y × (C^{u<j} × S^{u⩾j})` (copies indexed `0, …, n−1`):
`(p, q) ↦ Σ_{x, x′} σ_{(p₁,x),(q₁,x′)} Π_{u<j} N(|x_u⟩⟨x′_u|)_{c_u c′_u}
  Π_{u⩾j} [a′(x_u) = a′(x′_u), s(x_u) = s_u, s(x′_u) = s′_u]`. -/
noncomputable def stageState {Y A' S C : Type} [Fintype Y] [Fintype A'] [DecidableEq A']
    [Fintype S] [DecidableEq S] (N : Matrix (A' × S) (A' × S) ℂ →ₗ[ℂ] Matrix C C ℂ) {n : ℕ}
    (σ : Matrix (Y × (Fin n → A' × S)) (Y × (Fin n → A' × S)) ℂ) (j : ℕ) :
    Matrix (Y × (({u : Fin n // u.val < j} → C) × ({u : Fin n // j ≤ u.val} → S)))
      (Y × (({u : Fin n // u.val < j} → C) × ({u : Fin n // j ≤ u.val} → S))) ℂ :=
  Matrix.of fun p q => ∑ x : Fin n → A' × S, ∑ x' : Fin n → A' × S,
    σ (p.1, x) (q.1, x') *
      (∏ u : {u : Fin n // u.val < j},
        N (Matrix.single (x u.1) (x' u.1) 1) (p.2.1 u) (q.2.1 u)) *
      (∏ u : {u : Fin n // j ≤ u.val},
        if (x u.1).1 = (x' u.1).1 ∧ (x u.1).2 = p.2.2 u ∧ (x' u.1).2 = q.2.2 u then 1 else 0)

end DupuisDecoupling.SideInfo


