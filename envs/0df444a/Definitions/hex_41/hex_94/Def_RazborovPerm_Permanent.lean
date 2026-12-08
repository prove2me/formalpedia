-- Prove2me | Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent
-- name    : RazborovPerm_Permanent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:38.319232+00:00
-- url     : https://prove2.me/theorems/41943103-356c-5cd6-9582-184e73b182ce
-- title:
--   The logical permanent $f_m$, the parameters $s,r$, the relation $\vdash$, closed families and the lattice $\mathfrak M_m$
-- statement:
--   Let $V=\{v_1,\dots,v_m\}$, $W=\{w_1,\dots,w_m\}$, $e_{ij}=(v_i,w_j)$; a graph $E\in B_n$ ($n=m^2$) is a set of edges $e_{ij}$.
--
--   1. The logical permanent (18): $f_m=\bigvee_{\sigma\in S_m}\&_{i=1}^m x_{i\sigma(i)}$.
--   2. Matchings (every vertex of degree $\le1$) and perfect matchings (every degree $=1$).
--   3. $s=[\tfrac18\log_2 m]$ (20) and $r=[m^{1/4}(\log_2 m)^8]$ (21), $[\cdot]$ the integer part.
--   4. $\mathfrak U=\{E\in\mathrm{Par}\mid |E|\le s\}$; $E_1,\dots,E_r\vdash E_0$ iff $E_i\cap E_j\subseteq E_0$ for all $1\le i<j\le r$ (22); $\mathfrak U_1\vdash E$ iff some $E_1,\dots,E_r\in\mathfrak U_1$ have $E_1,\dots,E_r\vdash E$.
--   5. $\mathfrak U_1\subseteq\mathfrak U$ is closed if $\mathfrak U_1\vdash E$ implies $E\in\mathfrak U_1$ for every $E\in\mathfrak U$; the closure $\overline{\mathfrak U_1}$ is the least closed family containing $\mathfrak U_1$.
--   6. $\ulcorner E\urcorner=\{E_1\mid E\subseteq E_1\}$, $\ulcorner T\urcorner=\bigcup_{E\in T}\ulcorner E\urcorner$, and $\mathfrak M_m=\{\ulcorner\mathfrak U_1\urcorner\mid\mathfrak U_1\subseteq\mathfrak U\text{ closed}\}$.
--
--   **Formalization Note** The edge $e_{ij}$ is the pair $(i,j)\in$ `Fin m × Fin m`; $\log_2$ is `Real.logb 2`, $[\cdot]$ is `Nat.floor`, $m^{1/4}$ a real power. Tuples in $\vdash$ are ordered and may repeat members.
-- source:
--   Razborov, Math. Notes 37 (1985), Sec. 2, (18)–(22), p. 488

import Mathlib

set_option autoImplicit false

/-!
# The logical permanent and the lattice `𝔐ₘ`

Razborov, Math. Notes 37 (1985), Sec. 2, p. 488, (18)–(22).

`V = {v₁, …, vₘ}`, `W = {w₁, …, wₘ}`, `e_{ij} = (vᵢ, wⱼ)`; the edge `e_{ij}` is the pair
`(i, j) : Fin m × Fin m`, so a bipartite graph `E ∈ Bₙ` (`n = m²`) is a
`Finset (Fin m × Fin m)` and the variable `x_{ij}` is indexed by `(i, j)`.
-/

namespace RazborovPerm

/-- The logical permanent (18): `fₘ = ⋁_{σ ∈ Sₘ} &_{i=1}^m x_{iσ(i)}`. -/
def logicalPermanent (m : ℕ) (x : Fin m × Fin m → Bool) : Bool :=
  decide (∃ σ : Equiv.Perm (Fin m), ∀ i, x (i, σ i) = true)

/-- `E` is a matching: every vertex of `V ∪ W` has degree at most 1 in `E`. -/
def IsMatching {m : ℕ} (E : Finset (Fin m × Fin m)) : Prop :=
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.1 = e₂.1 → e₁ = e₂) ∧ (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁.2 = e₂.2 → e₁ = e₂)

/-- `E` is a perfect matching (`E ∈ Par*`): every vertex of `V ∪ W` has degree exactly 1. -/
def IsPerfectMatching {m : ℕ} (E : Finset (Fin m × Fin m)) : Prop :=
  IsMatching E ∧ (∀ i, ∃ j, (i, j) ∈ E) ∧ (∀ j, ∃ i, (i, j) ∈ E)

/-- `s = [(1/8) log₂ m]` (20). -/
noncomputable def sParam (m : ℕ) : ℕ :=
  ⌊(1 / 8 : ℝ) * Real.logb 2 m⌋₊

/-- `r = [m^{1/4} (log₂ m)^8]` (21). -/
noncomputable def rParam (m : ℕ) : ℕ :=
  ⌊(m : ℝ) ^ (1 / 4 : ℝ) * Real.logb 2 m ^ 8⌋₊

/-- `𝔘 = {E ∈ Par | card E ≤ s}`: the matchings with at most `s` edges. -/
def frakU (m : ℕ) : Set (Finset (Fin m × Fin m)) :=
  {E | IsMatching E ∧ E.card ≤ sParam m}

/-- `E₁, …, E_r ⊢ E₀` (22): `Eᵢ ∩ Eⱼ ⊆ E₀` for all `1 ≤ i < j ≤ r` (an ordered `r`-tuple,
repetitions allowed). Stated for any tuple length and ground type. -/
def TupleDerives {α : Type*} [DecidableEq α] {r : ℕ} (E : Fin r → Finset α) (E₀ : Finset α) :
    Prop :=
  ∀ i j : Fin r, i < j → E i ∩ E j ⊆ E₀

/-- `𝔘₁ ⊢ E`: some `E₁, …, E_r ∈ 𝔘₁` (`r = rParam m`) satisfy `E₁, …, E_r ⊢ E`. -/
def FamilyDerives (m : ℕ) (U₁ : Set (Finset (Fin m × Fin m))) (E : Finset (Fin m × Fin m)) :
    Prop :=
  ∃ Es : Fin (rParam m) → Finset (Fin m × Fin m), (∀ i, Es i ∈ U₁) ∧ TupleDerives Es E

/-- `𝔘₁ ⊆ 𝔘` is closed: `∀ E ∈ 𝔘, 𝔘₁ ⊢ E → E ∈ 𝔘₁`. -/
def IsClosedFamily (m : ℕ) (U₁ : Set (Finset (Fin m × Fin m))) : Prop :=
  U₁ ⊆ frakU m ∧ ∀ E ∈ frakU m, FamilyDerives m U₁ E → E ∈ U₁

/-- The closure `𝔘̄₁`: the intersection of all closed families containing `𝔘₁` (the smallest
closed family containing `𝔘₁ ⊆ 𝔘`; `𝔘` itself is closed). -/
def closure (m : ℕ) (U₁ : Set (Finset (Fin m × Fin m))) : Set (Finset (Fin m × Fin m)) :=
  ⋂₀ {U | IsClosedFamily m U ∧ U₁ ⊆ U}

/-- `⌜T⌝ = ⋃_{E ∈ T} ⌜E⌝`, with `⌜E⌝ = {E₁ ∈ Bₙ | E ⊆ E₁}`. -/
def upperClosure {α : Type*} (T : Set (Finset α)) : Set (Finset α) :=
  {E₁ | ∃ E ∈ T, E ⊆ E₁}

/-- `⌜E⌝ = {E₁ ∈ Bₙ | E ⊆ E₁}` (so `⌜E⌝ = ⌜{E}⌝`). -/
def upperOf {α : Type*} (E : Finset α) : Set (Finset α) :=
  {E₁ | E ⊆ E₁}

/-- `𝔐ₘ = {⌜𝔘₁⌝ | 𝔘₁ ⊆ 𝔘 closed}`. -/
def frakM (m : ℕ) : Set (Set (Finset (Fin m × Fin m))) :=
  {M | ∃ U₁, IsClosedFamily m U₁ ∧ M = upperClosure U₁}

end RazborovPerm


