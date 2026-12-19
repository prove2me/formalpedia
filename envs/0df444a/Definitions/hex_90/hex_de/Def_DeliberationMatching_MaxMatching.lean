-- Prove2me | Definitions.hex_90.hex_de.Def_DeliberationMatching_MaxMatching
-- name    : DeliberationMatching_MaxMatching
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:14.90947+00:00
-- url     : https://prove2.me/theorems/90de9321-dc69-55d8-8fcf-6528d3185792
-- title:
--   Maximum-cardinality matchings between $\Psi\Upsilon$ and $\Upsilon\Psi$, and a choice of matchings for all pairs
-- statement:
--   For candidates $\Psi,\Upsilon$ and a set $S$ of voters, $M\subseteq V\times V$ is a **maximum matching** between $S\cap\Psi\Upsilon$ and $S\cap\Upsilon\Psi$ if each pair $(u,v)\in M$ has $u\in S\cap\Psi\Upsilon$, $v\in S\cap\Upsilon\Psi$, no voter appears twice on a side, and $|M|=\min(|S\cap\Psi\Upsilon|,|S\cap\Upsilon\Psi|)$. With $S=V$ this is the protocol's matching $M_{\Psi\Upsilon}$; with $S$ a sample it is the matching of Section 6.2. A **choice of maximum matchings** gives one arbitrary maximum matching for every pair of distinct candidates, read from both sides ($M_{\Upsilon\Psi}$ is $M_{\Psi\Upsilon}$ with the pairs swapped).
--
--   **Formalization Note** The matching is arbitrary; theorems quantify over every choice (upper bounds) or state the choice they need.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 3, p. 6 (PDF 8); Section 6.2, step (3), p. 28 (PDF 30)

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

open scoped Classical in
/-- `M` is a **maximum-cardinality matching** between the voters of `S` who prefer `Ψ` to `Υ`
and the voters of `S` who prefer `Υ` to `Ψ`: every pair `(u, v) ∈ M` has `u ∈ S ∩ ΨΥ`,
`v ∈ S ∩ ΥΨ`, no voter is used twice on either side, and
`|M| = min(|S ∩ ΨΥ|, |S ∩ ΥΨ|)`.

arXiv:2511.00986v2, Section 3, p. 6 (PDF 8): "Form an arbitrary maximum cardinality matching
M_ΨΥ between voters in ΨΥ and voters in ΥΨ; that is, select |M_ΨΥ| = min{|ΨΥ|, |ΥΨ|} disjoint
pairs (u_i, v_i) with u_i ∈ ΨΥ and v_i ∈ ΥΨ". Section 6.2, p. 28 (PDF 30), step (3), uses the
same notion on a sample `S = 𝒯`. -/
def IsMaxMatchingOn {V C : Type} [Fintype V] (E : Election V C) (Ψ Υ : C) (S : Finset V)
    (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S ∧ E.prefers p.1 Ψ Υ ∧ E.prefers p.2 Υ Ψ) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
  (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧
  M.card = min (S.filter (fun v => E.prefers v Ψ Υ)).card (S.filter (fun v => E.prefers v Υ Ψ)).card

/-- A maximum matching between `ΨΥ` and `ΥΨ` in the whole electorate. -/
def IsMaxMatching {V C : Type} [Fintype V] (E : Election V C) (Ψ Υ : C)
    (M : Finset (V × V)) : Prop :=
  IsMaxMatchingOn E Ψ Υ Finset.univ M

open scoped Classical in
/-- A **choice of maximum matchings** for every pair of candidates: for `Ψ ≠ Υ`, `Mt Ψ Υ` is a
maximum matching between `ΨΥ` and `ΥΨ`, and `Mt Υ Ψ` is the same matching read from the other
side (one matching per unordered pair, as in the protocol). Each matching is arbitrary.

arXiv:2511.00986v2, Section 3, p. 6 (PDF 8), and footnote 2, p. 2 (PDF 4). -/
def IsMatchingSystem {V C : Type} [Fintype V] (E : Election V C)
    (Mt : C → C → Finset (V × V)) : Prop :=
  ∀ Ψ Υ, Ψ ≠ Υ → IsMaxMatching E Ψ Υ (Mt Ψ Υ) ∧ Mt Υ Ψ = (Mt Ψ Υ).image Prod.swap

end DeliberationMatching


