-- Prove2me | Definitions.hex_c6.hex_63.Def_DeliberationMatching_MassMatching
-- name    : DeliberationMatching_MassMatching
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:12.597512+00:00
-- url     : https://prove2.me/theorems/c6633a97-0372-56a0-9a37-84ff163d05b8
-- title:
--   Mass matchings with tie handling, $A$-/$C$-optimal matchings, $f(AC)$, $f(CB)$ and the prefix property
-- statement:
--   In the mass model a pairwise comparison is driven by a signed variable $S$ ($S=X$ for $(A,C)$, $S=Y$ for $(C,B)$): the first side is $\{S>0\}$ plus a part $\tau(v)\in[0,\rho(v)]$ of each point with $S(v)=0$ (**tie handling** of voters), the second side is the rest; a matched pair $(u,v)$ favours the first candidate if $S(u)+S(v)>0$, a fraction $\theta(u,v)\in[0,1]$ of it does if $S(u)+S(v)=0$. A **mass matching** $\mu\ge0$ has row sums at most the first-side masses, column sums at most the second-side masses, and total $\min(|\text{first}|,|\text{second}|)$. Its favourable mass is $W(\mu)$ ($W_{AC}$, resp. $W_{CB}$); it is **optimal** ($A$-optimal, resp. $C$-optimal) if it maximizes $W$. The weight is
--   $$f=\frac{|\text{first side}|+w\,W(\mu)}{1+w\min(|\text{first side}|,|\text{second side}|)}\qquad(f(AC)\text{ for }S=X,\ f(CB)\text{ for }S=Y).$$
--   The fixed convention of Definition 5.1 ($S\ge0$ is the first side, $S(u)+S(v)\ge0$ favours the first candidate) is `fixedTies`. The **prefix property** of $\mu$ (Lemma 5.7): its favourable part has first marginal equal to the top slice of the first side by $S$ and second marginal equal to the top slice of the second side by $S$ (highest $S<0$ first), and pairs them counter-monotonically.
--
--   **Formalization Note** Fractional tie handling is part of an instance: the proof of Lemma 5.9 splits tied voters and tied pairs into parts of mass $\varepsilon_2$, $\varepsilon_1$.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 5.4, pp. 16–19 (PDF 18–21); Lemma 5.7; Section 5.4.2

import Mathlib
import Definitions.hex_fe.hex_18.Def_DeliberationMatching_MassModel

set_option autoImplicit false

namespace DeliberationMatching

/-- **Tie handling** for one pairwise comparison in the mass model, driven by a signed
variable `S` (`S = X` for `(A, C)`, `S = Y` for `(C, B)`): `τ v` is the part of the mass of a
point with `S v = 0` that is counted on the first side (`AC`, resp. `CB`), and `θ u v` is the
fraction of the matched mass of a pair with `S u + S v = 0` whose deliberation favours the
first candidate.

arXiv:2511.00986v2, Section 5.4.2, proof of Lemma 5.9, p. 19 (PDF 21): "if ties are distributed
appropriately … select a subset of pairs P′ ⊆ P_t′ with mass ε₁ > 0. We set the deliberation for
every pair in P′ to prefer C … choose a subset S′ ⊆ S_t′ with mass ε₂ > 0 and set the ties so that
every voter in S′ is in CA." -/
structure TieRule (V : Type) where
  /-- mass of a tied point (`S v = 0`) counted on the first side -/
  τ : V → ℝ
  /-- fraction of the matched mass of a tied pair (`S u + S v = 0`) favouring the first side -/
  θ : V → V → ℝ

/-- A tie rule is valid for the mass `ρ`: `0 ≤ τ ≤ ρ` and `0 ≤ θ ≤ 1`. -/
def TieRule.Valid {V : Type} (ρ : V → ℝ) (t : TieRule V) : Prop :=
  (∀ v, 0 ≤ t.τ v ∧ t.τ v ≤ ρ v) ∧ (∀ u v, 0 ≤ t.θ u v ∧ t.θ u v ≤ 1)

/-- The fixed convention of Definition 5.1: a point with `S v = 0` is on the first side and a
pair with `S u + S v = 0` favours the first candidate ("v ∈ AC if and only if X(v) ⩾ 0, and a
matched pair (u, v) favors A … if and only if X(u) + X(v) ⩾ 0", p. 12, PDF 14). -/
def fixedTies {V : Type} (ρ : V → ℝ) : TieRule V := ⟨ρ, fun _ _ => 1⟩

open scoped Classical in
/-- The mass of the point `v` on the first side (`AC` for `S = X`, `CB` for `S = Y`). -/
noncomputable def firstMass {V : Type} (ρ S : V → ℝ) (t : TieRule V) (v : V) : ℝ :=
  if 0 < S v then ρ v else if S v = 0 then t.τ v else 0

/-- The mass of the point `v` on the second side (`CA`, resp. `BC`). -/
noncomputable def secondMass {V : Type} (ρ S : V → ℝ) (t : TieRule V) (v : V) : ℝ :=
  ρ v - firstMass ρ S t v

open scoped Classical in
/-- The fraction of the matched mass of the pair `(u, v)` (first side × second side) whose
deliberation favours the first candidate: `1` if `S u + S v > 0`, `θ u v` if `= 0`, else `0`. -/
noncomputable def favFrac {V : Type} (S : V → ℝ) (t : TieRule V) (u v : V) : ℝ :=
  if 0 < S u + S v then 1 else if S u + S v = 0 then t.θ u v else 0

/-- A **matching of masses** between the first and the second side: `μ u v ≥ 0` is the mass of
pairs (first-side part of `u`, second-side part of `v`); row sums are at most the first-side masses,
column sums at most the second-side masses, and the total matched mass is
`min(|first side|, |second side|)` (a maximum matching).

arXiv:2511.00986v2, Section 5.4, p. 16 (PDF 18), with the Remark of p. 13 (PDF 15): "these
arguments can be extended to the continuum over voters by shifting the probability mass". -/
def IsMassMatching {V : Type} [Fintype V] (ρ S : V → ℝ) (t : TieRule V) (μ : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ μ u v) ∧
  (∀ u, ∑ v, μ u v ≤ firstMass ρ S t u) ∧
  (∀ v, ∑ u, μ u v ≤ secondMass ρ S t v) ∧
  ∑ u, ∑ v, μ u v = min (∑ v, firstMass ρ S t v) (∑ v, secondMass ρ S t v)

/-- The matched mass favouring the first candidate (`W_AC` for `S = X`, `W_CB` for `S = Y`). -/
noncomputable def winMass {V : Type} [Fintype V] (S : V → ℝ) (t : TieRule V)
    (μ : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v, μ u v * favFrac S t u v

/-- An **optimal** mass matching (`A`-optimal for `S = X`, `C`-optimal for `S = Y`): it maximizes
the favourable matched mass among all mass matchings.

arXiv:2511.00986v2, Section 5.4, p. 16 (PDF 18): "choosing the matchings with the greatest number of
AC wins for X (resp. CB wins for Y). Call them the A-optimal (A, C) matching and the C-optimal
(C, B) matching". -/
def IsOptimalMassMatching {V : Type} [Fintype V] (ρ S : V → ℝ) (t : TieRule V)
    (μ : V → V → ℝ) : Prop :=
  IsMassMatching ρ S t μ ∧ ∀ μ', IsMassMatching ρ S t μ' → winMass S t μ' ≤ winMass S t μ

/-- The tournament weight of the first candidate in the mass model (total mass `1`):
`f = (|first side| + w · W) / (1 + w · min(|first side|, |second side|))`, i.e. Eq. (6) with
`n = 1` (`f(AC)` for `S = X`, `f(CB)` for `S = Y`).

arXiv:2511.00986v2, Eq. (6), p. 11 (PDF 13), and Section 5.4.2, p. 18 (PDF 20). -/
noncomputable def massWeight {V : Type} [Fintype V] (w : ℝ) (ρ S : V → ℝ) (t : TieRule V)
    (μ : V → V → ℝ) : ℝ :=
  (∑ v, firstMass ρ S t v + w * winMass S t μ) /
    (1 + w * min (∑ v, firstMass ρ S t v) (∑ v, secondMass ρ S t v))

/-- The **prefix property** of a mass matching `μ` for the signed variable `S` under the fixed
convention (`S ≥ 0` is the first side, `S u + S v ≥ 0` favours the first candidate). Let
`μ₊ u v = μ u v · favFrac` be its favourable part. (i) Its first marginal is the top slice of the
first side by `S` (if a point with a smaller `S` is used, every point with a larger `S` is used
fully) and its second marginal is the top slice of the second side by `S` (highest `S < 0`, i.e.
closest to `0`, first); (ii) it is counter-monotone: `S u₁ > S u₂ → S v₁ ≤ S v₂` for pairs in its
support.

arXiv:2511.00986v2, Lemma 5.7, p. 17 (PDF 19), (i)–(ii), and Section 5.4.1, p. 17 (PDF 19):
"these pairs come from pairing the W_AC mass of highest X(u) ⩾ 0 (the prefix of AC) with the W_AC
mass with highest X(v) < 0 (the suffix of CA) counter-monotonically". -/
def HasPrefixProperty {V : Type} [Fintype V] (ρ S : V → ℝ) (μ : V → V → ℝ) : Prop :=
  let μp : V → V → ℝ := fun u v => μ u v * favFrac S (fixedTies ρ) u v
  (∀ u u', S u' < S u → 0 < ∑ v, μp u' v → ∑ v, μp u v = firstMass ρ S (fixedTies ρ) u) ∧
  (∀ v v', S v' < S v → 0 < ∑ u, μp u v' → ∑ u, μp u v = secondMass ρ S (fixedTies ρ) v) ∧
  (∀ u₁ v₁ u₂ v₂, 0 < μp u₁ v₁ → 0 < μp u₂ v₂ → S u₂ < S u₁ → S v₁ ≤ S v₂)

end DeliberationMatching


