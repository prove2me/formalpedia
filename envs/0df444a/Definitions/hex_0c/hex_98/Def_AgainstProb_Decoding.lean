-- Prove2me | Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding
-- name    : AgainstProb_Decoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:47.531468+00:00
-- url     : https://prove2.me/theorems/0c981a39-6749-5d00-9be0-7ae9a7c6807e
-- title:
--   Restriction M|Π, decoding operations and ε-decodability (Definitions B.1, B.2), asymptotic entropy (Definition 5), asymptotic size (Definition B.13), efficient representations (p. 7)
-- statement:
--   Let $H$ be a complex Hilbert space.
--
--   1. **Restriction (p. 6).** $M|_\Pi$ has the outcome space of $M$ and effects $\Pi M(F)\Pi$ (not renormalized); $\mathcal M|_\Pi=\{M|_\Pi : M\in\mathcal M\}$.
--   2. **Definition B.1.** A semi-algebra is a set semiring containing $\Omega$. A decoding operation for $(\Omega,\Sigma)$ from a set $\mathcal O$ of operators consists of a semi-algebra $S$ generating $\Sigma$ and closed under finite disjoint unions, and for every $F$ finitely supported coefficients $p_E(F)\ge0$, $E\in\mathcal O$. Its output on $\rho$ is $F\mapsto\sum_E p_E(F)\operatorname{tr}(E\rho)$; its error for $M$ is $\sup_{F\in S}|\text{output}(F)-\operatorname{tr}(M(F)\rho)|$ (B.2).
--   3. **Definition B.2.** $P_{\mathcal M}$ is $\varepsilon$-decodable from $\mathcal O$ if for every $M$ there is a sequence $(D^{(k)}_M)_k$ of decoding operations with $\limsup_k\sup_{M\in\mathcal M}\text{error}<\varepsilon$ for every $\rho\in D(H)$ (limsup in $[0,\infty]$).
--   4. **Definition 5.** A nested projector family: orthogonal projections $\Pi_n$ with increasing ranges, finite rank, $\operatorname{rank}\Pi_n\ge2^n$ (the paper's $\Pi_{2^n}$). The asymptotic entropy of $P_{\mathcal M}$ is at most $(H_n)$ if for some nested family and some zero-sequence $(\varepsilon_n)$, for every $n$ a set $\mathcal O$ of positive operators with $|\mathcal O|\le H_n$ $\varepsilon_n$-decodes $P_{\mathcal M|_{\Pi_n}}$.
--   5. **Definition B.13.** The asymptotic size of $\mathcal M$ is at most $(S_n)$ if for some nested family $|\mathcal M|_{\Pi_n}|\le S_n$ for all $n$.
--   6. **Efficient (p. 7).** There are nested subspaces $V_d$ ($\dim V_d=d$, $d\ge1$), the projections $\Pi_d$ onto them, and sets $\mathcal M_d$ with $\mathcal M=\bigcup_{d\ge1}\mathcal M_d$, such that: $\mathcal M_d$ is tomographically complete on states supported in $V_d$; for $d\le D$, $P_{\mathcal M_D|_{\Pi_d}}$ is decodable with $\varepsilon=0$ from the effects of $\mathcal M_d$ (one decoding operation per measurement with error $0$ for every state); and for constants $C,k$ there are at most $Cd^k$ positive operators $G_d$ such that every effect $M(F)$ of a measurement in $\mathcal M_d$ is a finite nonnegative combination of elements of $G_d$ (for a finite-outcome POVM, its elements form such a $G_d$).
--
--   **Formalization Note** All counts are `Set.encard` (infinite sets count as $\infty$).
-- source:
--   arXiv:2601.18872v2, Section 4 and Definition 5, pp. 6-7; Definitions B.1, B.2, p. 21; Definition B.13, p. 30

import Mathlib
import Definitions.hex_9c.hex_eb.Def_AgainstProb_Quantum

/-!
Decoding layer for Hausmann and Renner, arXiv:2601.18872v2: the restriction `M|Π` and asymptotic
entropy (Section 4 and Definition 5, p. 6), efficient representations (p. 7), decoding operations
and ε-decodability (Definitions B.1, B.2, p. 21) and asymptotic size (Definition B.13, p. 30).

Conventions.
* A semi-algebra on `Ω` is a set semiring (Mathlib `IsSetSemiring`: contains `∅`, closed under
  intersections, differences are finite disjoint unions) containing `Ω`.
* A decoding operation (Definition B.1) carries its own semi-algebra `S` generating `Σ_M` and
  closed under finite (binary) disjoint unions, and for every `F` finitely supported coefficients
  `p_E(F) ≥ 0` on `O` (a `Finsupp` with support in `O`). Its output on a state is
  `F ↦ Σ_E p_E(F) tr(E ρ)`; its error is `sup_{F ∈ S} |output(F) − tr(M(F) ρ)|` (B.2).
* ε-decodability (Definition B.2) takes the `limsup` over `k` of the supremum over `M ∈ M` in
  `ℝ≥0∞` (unbounded sequences allowed) and requires it to be `< ε` for every `ρ ∈ D(H)`.
* Counts (`|O|`, `|M|_Π|`, the number of distinct effects) are `Set.encard` (`⊤` on infinite sets).
* Projector families: orthogonal projections (`IsStarProjection`), nested (increasing ranges), of
  finite rank with `rank Π_n ≥ 2^n`; the paper's `Π_{2^n}` is written `Π n`.
-/

noncomputable section

namespace AgainstProb

open QAlgorithms.Papers.Independent.Next46.P02 MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The restriction `M|Π` of an operator-valued set function by an operator `Π`: effects
`Π M(F) Π`, same outcome space, not renormalized (Section 4, p. 6). -/
def OpMeasure.restrict (P : H →L[ℂ] H) (M : OpMeasure H) : OpMeasure H where
  Ω := M.Ω
  eff F := P * M.eff F * P
  eff_nonmeas F hF := by simp [M.eff_nonmeas F hF]

/-- `M|Π = {M|Π : M ∈ M}` for a set of POVMs. -/
def restrictSet (P : H →L[ℂ] H) (M : Set (POVM H)) : Set (OpMeasure H) :=
  (fun N : POVM H => N.toOpMeasure.restrict P) '' M

/-- A set of POVMs viewed as operator-valued set functions. -/
def toOpSet (M : Set (POVM H)) : Set (OpMeasure H) := (fun N : POVM H => N.toOpMeasure) '' M

/-- A semi-algebra: a set semiring that contains the whole space. -/
def IsSemiAlgebra {Ω : Type*} (S : Set (Set Ω)) : Prop :=
  IsSetSemiring S ∧ Set.univ ∈ S

/-- Definition B.1: a decoding operation for an outcome space `(Ω, Σ)` from a set `O` of operators:
a semi-algebra `S` generating `Σ`, closed under finite disjoint unions, and finitely supported
coefficients `p_E(F) ≥ 0`, `E ∈ O`, for every `F`. -/
structure DecodingOp (O : Set (H →L[ℂ] H)) (Ω : Type) [MeasurableSpace Ω] where
  /-- The semi-algebra `S`. -/
  S : Set (Set Ω)
  semiAlg : IsSemiAlgebra S
  generates : MeasurableSpace.generateFrom S = ‹MeasurableSpace Ω›
  disjUnion : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B → A ∪ B ∈ S
  /-- The coefficients `p_E(F)`. -/
  p : Set Ω → (H →L[ℂ] H) →₀ ℝ
  p_nonneg : ∀ F E, 0 ≤ p F E
  p_support : ∀ F, ((p F).support : Set (H →L[ℂ] H)) ⊆ O

/-- The output `D((tr(E ρ))_{E ∈ O})(F) = Σ_E p_E(F) tr(E ρ)` of a decoding operation (B.1). -/
def DecodingOp.output {O : Set (H →L[ℂ] H)} {Ω : Type} [MeasurableSpace Ω] (D : DecodingOp O Ω)
    (ρ : H →L[ℂ] H) (F : Set Ω) : ℝ :=
  (D.p F).sum (fun E c => c * tr (E * ρ))

/-- The decoding error `‖D((tr(E ρ))_E) − P_M(ρ)‖ = sup_{F ∈ S} |D(…)(F) − tr(M(F) ρ)|` (B.2). -/
def DecodingOp.error {O : Set (H →L[ℂ] H)} (M : OpMeasure H) (D : DecodingOp O M.Ω)
    (ρ : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ F ∈ D.S, ENNReal.ofReal |D.output ρ F - tr (M.eff F * ρ)|

/-- Definition B.2: `P_M` can be `ε`-decoded from `O` if for every `M ∈ M` there is a sequence
`(D^(k)_M)_k` of decoding operations with, for every `ρ ∈ D(H)`,
`limsup_k sup_{M ∈ M} ‖D^(k)_M((tr(E ρ))_E) − P_M(ρ)‖ < ε`. -/
def Decodable (M : Set (OpMeasure H)) (O : Set (H →L[ℂ] H)) (ε : ℝ) : Prop :=
  ∃ D : (N : OpMeasure H) → ℕ → DecodingOp O N.Ω,
    ∀ ρ : DensityOp H,
      limsup (fun k => ⨆ N ∈ M, (D N k).error N ρ.1) atTop < ENNReal.ofReal ε

/-- A nested family of finite-rank orthogonal projections with `rank Π_n ≥ 2^n` (Definitions 5 and
B.13; the paper's `Π_{2^n}` is `P n`). -/
def IsNestedProjFamily (P : ℕ → H →L[ℂ] H) : Prop :=
  (∀ n, IsStarProjection (P n)) ∧
    (∀ n, LinearMap.range (P n : H →ₗ[ℂ] H) ≤ LinearMap.range (P (n + 1) : H →ₗ[ℂ] H)) ∧
    (∀ n, FiniteDimensional ℂ (LinearMap.range (P n : H →ₗ[ℂ] H)) ∧
      2 ^ n ≤ Module.finrank ℂ (LinearMap.range (P n : H →ₗ[ℂ] H)))

/-- Definition 5 (p. 6): the asymptotic entropy of `P_M` is at most `(H_n)_n` if there are a nested
family of finite-rank projectors `Π_n` with `rank Π_n ≥ 2^n` and a zero-sequence `ε_n` such that
`H^{ε_n}(P_{M|Π_n}) ≤ H_n`, i.e. for every `n` some set `O` of positive operators with
`|O| ≤ H_n` `ε_n`-decodes `P_{M|Π_n}`. -/
def AsymptoticEntropyAtMost (M : Set (POVM H)) (Hn : ℕ → ℝ) : Prop :=
  ∃ P : ℕ → H →L[ℂ] H, IsNestedProjFamily P ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∃ O : Set (H →L[ℂ] H), (∀ E ∈ O, 0 ≤ E) ∧
        (O.encard : ℝ≥0∞) ≤ ENNReal.ofReal (Hn n) ∧ Decodable (restrictSet (P n) M) O (ε n)

/-- Definition B.13 (p. 30): the asymptotic size of `M` is at most `(S_n)_n` if there is a nested
family of finite-rank projectors `Π_n` with `rank Π_n ≥ 2^n` and `|M|_{Π_n}| ≤ S_n` for all `n`
(the number of distinct restricted measurements). -/
def AsymptoticSizeAtMost (M : Set (POVM H)) (Sn : ℕ → ℝ) : Prop :=
  ∃ P : ℕ → H →L[ℂ] H, IsNestedProjFamily P ∧
    ∀ n, ((restrictSet (P n) M).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Sn n)

/-- The effects `{M(F) : M ∈ M, F ∈ Σ_M}` of a set of POVMs. -/
def effectsOf (M : Set (POVM H)) : Set (H →L[ℂ] H) :=
  {E | ∃ N ∈ M, ∃ F : Set N.Ω, MeasurableSet F ∧ E = N.eff F}

/-- Exact decodability ("Definition 4 with ε = 0", p. 7): for every `M ∈ M` one decoding operation
from `O` reproduces `P_M(ρ)` with error `0` for every state `ρ`. -/
def ExactlyDecodable (M : Set (OpMeasure H)) (O : Set (H →L[ℂ] H)) : Prop :=
  ∀ N ∈ M, ∃ D : DecodingOp O N.Ω, ∀ ρ : DensityOp H, D.error N ρ.1 = 0

/-- Efficient representation (p. 7). `M` is efficient if there are nested subspaces
`V_1 ⊆ V_2 ⊆ …` with `dim V_d = d`, the orthogonal projections `Π_d` onto them, and sets `M_d`
(`d ≥ 1`) with `M = ⋃_d M_d` such that
* each `M_d` is tomographically complete on the `d`-dimensional system `V_d` (states supported in
  `V_d`, `Π_d ρ Π_d = ρ`, are determined by their `M_d`-statistics);
* consistency: for `d ≤ D`, `P_{M_D|Π_d}` is decodable with `ε = 0` from the effects of `M_d`;
* the number of distinct effects of `M_d` grows at most polynomially in `d`: there are at most
  `C d^k` positive operators `G_d` such that every effect `M(F)` of a measurement in `M_d` is a
  finite nonnegative combination of them (for a finite-outcome POVM, `G_d` = its elements
  `M({x})`; taking `G_d` = all effects `M(F)` is also allowed). -/
def Efficient (M : Set (POVM H)) : Prop :=
  ∃ (V : ℕ → Submodule ℂ H) (P : ℕ → H →L[ℂ] H) (Md : ℕ → Set (POVM H)),
    (∀ d, V d ≤ V (d + 1)) ∧
    (∀ d, 1 ≤ d → FiniteDimensional ℂ (V d) ∧ Module.finrank ℂ (V d) = d) ∧
    (∀ d, IsStarProjection (P d) ∧ LinearMap.range (P d : H →ₗ[ℂ] H) = V d) ∧
    M = (⋃ d ∈ {d : ℕ | 1 ≤ d}, Md d) ∧
    (∀ d, 1 ≤ d → ∀ ρ σ : DensityOp H, P d * ρ.1 * P d = ρ.1 → P d * σ.1 * P d = σ.1 →
      (∀ N ∈ Md d, ∀ F : Set N.Ω, MeasurableSet F →
        tr (N.eff F * ρ.1) = tr (N.eff F * σ.1)) → ρ = σ) ∧
    (∀ d D, 1 ≤ d → d ≤ D → ExactlyDecodable (restrictSet (P d) (Md D)) (effectsOf (Md d))) ∧
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∃ G : Set (H →L[ℂ] H), (∀ X ∈ G, 0 ≤ X) ∧
      (G.encard : ℝ≥0∞) ≤ (C : ℝ≥0∞) * (d : ℝ≥0∞) ^ k ∧
      ∀ E ∈ effectsOf (Md d), ∃ c : (H →L[ℂ] H) →₀ ℝ, (∀ X, 0 ≤ c X) ∧
        ((c.support : Set (H →L[ℂ] H)) ⊆ G) ∧ E = c.sum (fun X a => a • X)

end AgainstProb


