-- Prove2me | Definitions.hex_9f.hex_90.Def_DeliberationMatching_FractionalScore
-- name    : DeliberationMatching_FractionalScore
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T18:02:30.617432+00:00
-- url     : https://prove2.me/theorems/9f9072e4-4675-5712-9971-ab834e912dbe
-- title:
--   Fractional matching score $\mathcal W_{AB}$ (Eq. (17)), population weight $f$, sampled weight $\hat f$ and the sampling law
-- statement:
--   For $A\ne B$, $u\in AB$, $v\in BA$: $D_{u,v}=\mathbf 1[d(u,A)+d(v,A)\le d(u,B)+d(v,B)]$ and
--   $$\mathcal W_{AB}=\frac1{|AB|\,|BA|}\sum_{u\in AB,v\in BA}D_{u,v}\quad\text{(Eq. (17))},\qquad W_{AB}=\min\{|AB|,|BA|\}\,\mathcal W_{AB},$$
--   $\mathrm{score}(AB;w)=(|AB|+wW_{AB})/n$ and $f(AB;w)=\mathrm{score}(AB;w)/(\mathrm{score}(AB;w)+\mathrm{score}(BA;w))$, where $W_{BA}$ uses the mirrored indicator. For a sample $(\mathcal T,M_{\mathcal T})$ of $T$ voters and a matching of $\mathcal T_{AB}\times\mathcal T_{BA}$: $\hat W_{AB}$ counts matched pairs with $D_{u,v}=1$, $\hat W_{BA}$ those with the mirrored indicator, $\widehat{\mathrm{score}}(AB;w)=(|\mathcal T_{AB}|+w\hat W_{AB})/T$ and $\hat f(AB;w)=\widehat{\mathrm{score}}(AB;w)/(\widehat{\mathrm{score}}(AB;w)+\widehat{\mathrm{score}}(BA;w))$. The **sampling law** for $(A,B)$ draws a uniform $T$-subset $\mathcal T\subseteq V$ (without replacement) and then a uniform maximum matching of $\mathcal T_{AB}\times\mathcal T_{BA}$.
--
--   **Formalization Note** $\mathcal W_{AB}$ is $0/0=0$ when a side is empty; it then only appears multiplied by $\min\{|AB|,|BA|\}=0$, which is the correct expected count, or under nonemptiness hypotheses (Lemma 6.1). Ties count for $A$ in $D_{u,v}$ and for $B$ in the mirrored indicator, as in Eq. (17).
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 6.1–6.2, pp. 27–28 (PDF 29–30), Eq. (17)

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance
import Definitions.hex_90.hex_de.Def_DeliberationMatching_MaxMatching

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

open scoped Classical in
/-- `D_{u,v} = 1[d(u, A) + d(v, A) ⩽ d(u, B) + d(v, B)]`: the pair `(u, v)` favours `A` over `B`
(ties count for `A`).

arXiv:2511.00986v2, Section 6.1, p. 27 (PDF 29). -/
noncomputable def delibIndicator {V C : Type} (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) (u v : V) : ℝ :=
  if vcDist D u A + vcDist D v A ≤ vcDist D u B + vcDist D v B then 1 else 0

/-- `𝒲_AB = (1 / (|AB| · |BA|)) Σ_{u ∈ AB, v ∈ BA} D_{u,v}`, Eq. (17): the fraction of disagreeing
voter pairs whose deliberation favours `A`.

arXiv:2511.00986v2, Eq. (17), p. 27 (PDF 29).

**Formalization Note.** When `AB` or `BA` is empty the quotient is `0 / 0 = 0` in Lean; it is
only ever used multiplied by `min(|AB|, |BA|) = 0` (in `fracWins`), or under nonemptiness
hypotheses (Lemma 6.1). -/
noncomputable def fracAgree {V C : Type} [Fintype V] (E : Election V C)
    (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) : ℝ :=
  (∑ u ∈ prefSet E A B, ∑ v ∈ prefSet E B A, delibIndicator D A B u v) /
    ((prefSet E A B).card * (prefSet E B A).card)

/-- The fractional matching wins `W_AB = min(|AB|, |BA|) · 𝒲_AB` (the expected number of `A ≻ B`
pairs of a uniformly random maximum matching). `W_BA = fracWins E D B A` uses the mirrored
indicator (ties count for `B`).

arXiv:2511.00986v2, Section 6.1, p. 27 (PDF 29): "we now redefine W_AB to be the expected mass of
A ≻ B pairs under a uniformly random maximum matching, so W_AB = min{|AB|, |BA|} · 𝒲_AB". -/
noncomputable def fracWins {V C : Type} [Fintype V] (E : Election V C)
    (D : V ⊕ C → V ⊕ C → ℝ) (A B : C) : ℝ :=
  min ((prefSet E A B).card : ℝ) ((prefSet E B A).card : ℝ) * fracAgree E D A B

/-- The fractional matching score `score(AB; w) = (|AB| + w · W_AB) / n`. -/
noncomputable def fracScore {V C : Type} [Fintype V] (E : Election V C)
    (D : V ⊕ C → V ⊕ C → ℝ) (w : ℝ) (A B : C) : ℝ :=
  ((prefSet E A B).card + w * fracWins E D A B) / Fintype.card V

/-- The population tournament weight of Section 6.1:
`f(AB; w) = score(AB; w) / (score(AB; w) + score(BA; w))` with the fractional matching score.

arXiv:2511.00986v2, Section 6.1, pp. 27–28 (PDF 29–30). -/
noncomputable def fracWeight {V C : Type} [Fintype V] (E : Election V C)
    (D : V ⊕ C → V ⊕ C → ℝ) (w : ℝ) (A B : C) : ℝ :=
  fracScore E D w A B / (fracScore E D w A B + fracScore E D w B A)

open scoped Classical in
/-- The number of pairs `(u, v)` of a matching `M` (with `u ∈ AB`, `v ∈ BA`) whose deliberation
favours `A`, i.e. with `D_{u,v} = 1` (`Ŵ_AB` when `M` is the sample matching). -/
noncomputable def matchedAgree {V C : Type} (D : V ⊕ C → V ⊕ C → ℝ) (A B : C)
    (M : Finset (V × V)) : ℕ :=
  (M.filter (fun p => vcDist D p.1 A + vcDist D p.2 A ≤ vcDist D p.1 B + vcDist D p.2 B)).card

open scoped Classical in
/-- The sampled tournament weight `f̂(AB; w)` of Section 6.2, step (4), for a sample
`x = (𝒯, M_𝒯)` of `T` voters and a matching of `𝒯_AB × 𝒯_BA`:
`score^(AB; w) = (|𝒯_AB| + w · Ŵ_AB) / T`, `score^(BA; w) = (|𝒯_BA| + w · Ŵ_BA) / T`,
`f̂(AB; w) = score^(AB; w) / (score^(AB; w) + score^(BA; w))`, where `Ŵ_AB` counts matched pairs
with `D_{u,v} = 1` and `Ŵ_BA` matched pairs with the mirrored indicator.

arXiv:2511.00986v2, Section 6.2, step (4), p. 28 (PDF 30). -/
noncomputable def sampleWeight {V C : Type} (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ)
    (T : ℕ) (w : ℝ) (A B : C) (x : Finset V × Finset (V × V)) : ℝ :=
  let sAB : ℝ := ((x.1.filter (fun v => E.prefers v A B)).card + w * matchedAgree D A B x.2) / T
  let sBA : ℝ := ((x.1.filter (fun v => E.prefers v B A)).card +
    w * (x.2.filter (fun p => vcDist D p.1 B + vcDist D p.2 B ≤ vcDist D p.1 A + vcDist D p.2 A)).card) / T
  sAB / (sAB + sBA)

open scoped Classical in
/-- `P` is the **law of one sampling round** for the ordered pair `(A, B)`: a uniformly random
`T`-subset `𝒯` of `V` (without replacement), then, given `𝒯`, a uniformly random maximum matching
of `𝒯_AB × 𝒯_BA`. The probability of `(𝒯, M)` is `C(n, T)⁻¹ · (#max matchings on 𝒯)⁻¹` when
`|𝒯| = T` and `M` is a maximum matching on `𝒯`, and `0` otherwise.

arXiv:2511.00986v2, Section 6.2, steps (1)–(3), p. 28 (PDF 30). -/
def IsSampleLaw {V C : Type} [Fintype V] (E : Election V C) (T : ℕ) (A B : C)
    (P : PMF (Finset V × Finset (V × V))) : Prop :=
  ∀ x : Finset V × Finset (V × V),
    P x = if x.1.card = T ∧ IsMaxMatchingOn E A B x.1 x.2 then
      ((Fintype.card V).choose T : ENNReal)⁻¹ *
        ((Finset.univ.filter (fun M : Finset (V × V) => IsMaxMatchingOn E A B x.1 M)).card : ENNReal)⁻¹
    else 0

end DeliberationMatching


