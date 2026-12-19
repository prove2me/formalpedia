-- Prove2me | Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol
-- name    : DeliberationMatching_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:57.997412+00:00
-- url     : https://prove2.me/theorems/52c58345-2766-5d9c-a7c8-8e690c2f9b52
-- title:
--   The deliberation-via-matching protocol: $W_{\Psi\Upsilon}$, scores, $f(\Psi\Upsilon;w)$ (Eq. (1)) and the winners
-- statement:
--   Given an outcome table and a choice of maximum matchings, $W_{\Psi\Upsilon}$ is the number of pairs of $M_{\Psi\Upsilon}$ whose deliberation favours $\Psi$ (so $W_{\Upsilon\Psi}=|M_{\Psi\Upsilon}|-W_{\Psi\Upsilon}$). With $n=|V|$ and $w\ge0$,
--   $$\mathrm{score}(\Psi\Upsilon;w)=\frac{|\Psi\Upsilon|+w\,W_{\Psi\Upsilon}}{n},\qquad f(\Psi\Upsilon;w)=\frac{\mathrm{score}(\Psi\Upsilon;w)}{\mathrm{score}(\Psi\Upsilon;w)+\mathrm{score}(\Upsilon\Psi;w)}\quad\text{(Eq. (1))}.$$
--   The **winners** of the protocol with parameters $(\lambda,w)$ are the members of $\mathrm{WUS}_\lambda$ of the tournament $f(\cdot;w)$; any of them may be selected.
--
--   **Formalization Note** For $\Psi\ne\Upsilon$, $n\ge1$ and $w\ge0$ the denominator is $1+w|M_{\Psi\Upsilon}|/n>0$, so Lean's $x/0=0$ never enters.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 3, pp. 6–7 (PDF 8–9), Eq. (1)

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance
import Definitions.hex_02.hex_b0.Def_DeliberationMatching_DeliberationOutcome
import Definitions.hex_90.hex_de.Def_DeliberationMatching_MaxMatching
import Definitions.hex_db.hex_57.Def_DeliberationMatching_WeightedUncoveredSet

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

open scoped Classical in
/-- `W_ΨΥ`: the number of matched pairs of `Mt Ψ Υ` whose deliberation favours `Ψ`.

arXiv:2511.00986v2, Section 3, p. 6 (PDF 8): "let W_ΨΥ denote the number of matched pairs that
favor Ψ, and W_ΥΨ = |M_ΨΥ| − W_ΨΥ the number that favor Υ." With a matching system
(`Mt Υ Ψ` = `Mt Ψ Υ` swapped) and a deliberation-outcome table, `W_ΥΨ = |M_ΨΥ| − W_ΨΥ`. -/
noncomputable def matchWins {V C : Type} (out : V → V → C → C → Prop)
    (Mt : C → C → Finset (V × V)) (Ψ Υ : C) : ℕ :=
  ((Mt Ψ Υ).filter (fun p => out p.1 p.2 Ψ Υ)).card

/-- The weighted pairwise score `score(ΨΥ; w) = (|ΨΥ| + w · W_ΨΥ) / n`.

arXiv:2511.00986v2, Section 3, p. 7 (PDF 9). -/
noncomputable def score {V C : Type} [Fintype V] (E : Election V C)
    (out : V → V → C → C → Prop) (Mt : C → C → Finset (V × V)) (w : ℝ) (Ψ Υ : C) : ℝ :=
  ((prefSet E Ψ Υ).card + w * matchWins out Mt Ψ Υ) / Fintype.card V

/-- The protocol's tournament weight, Eq. (1):
`f(ΨΥ; w) = score(ΨΥ; w) / (score(ΨΥ; w) + score(ΥΨ; w))`.

arXiv:2511.00986v2, Section 3, Eq. (1), p. 7 (PDF 9). For distinct candidates, `n ≥ 1` and
`w ≥ 0` the denominator is `1 + w · |M_ΨΥ| / n > 0`, so no division by zero occurs. -/
noncomputable def protocolWeight {V C : Type} [Fintype V] (E : Election V C)
    (out : V → V → C → C → Prop) (Mt : C → C → Finset (V × V)) (w : ℝ) (Ψ Υ : C) : ℝ :=
  score E out Mt w Ψ Υ / (score E out Mt w Ψ Υ + score E out Mt w Υ Ψ)

/-- The **winners of the deliberation-via-matching protocol** with parameters `(λ, w)`: the
`λ`-weighted uncovered set of the tournament `f(·; w)`. Any element may be selected.

arXiv:2511.00986v2, Section 3, p. 7 (PDF 9): "The final collective decision is obtained by
applying the λ-weighted uncovered set rule WUS_λ (as defined in Section 2) to this tournament." -/
def protocolWinners {V C : Type} [Fintype V] (E : Election V C)
    (out : V → V → C → C → Prop) (Mt : C → C → Finset (V × V)) (lam w : ℝ) : Set C :=
  WUS lam (protocolWeight E out Mt w)

end DeliberationMatching


