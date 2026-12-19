-- Prove2me | Definitions.hex_02.hex_b0.Def_DeliberationMatching_DeliberationOutcome
-- name    : DeliberationMatching_DeliberationOutcome
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:06.723116+00:00
-- url     : https://prove2.me/theorems/02b01f51-e433-5eff-b4d0-3d3c3b69e9b2
-- title:
--   Pairwise deliberation outcomes with consistent tie resolution
-- statement:
--   A **deliberation-outcome table** assigns to every pair of voters $\{u,v\}$ and every pair of distinct candidates $(\Psi,\Upsilon)$ the candidate the pair supports: the pair supports $\Psi$ whenever $d(u,\Psi)+d(v,\Psi)<d(u,\Upsilon)+d(v,\Upsilon)$; on equality the instance picks either outcome. Formally `out u v Ψ Υ` is symmetric in $u,v$, exactly one of `out u v Ψ Υ`, `out u v Υ Ψ` holds for $\Psi\neq\Upsilon$, and the strict inequality forces the outcome.
--
--   **Formalization Note** Ties are resolved by the table, consistently (one outcome per pair of voters and pair of candidates), which covers every tie resolution of the paper. Deliberation changes neither rankings nor locations.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 2, p. 6 (PDF 8)

import Mathlib
import Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance

set_option autoImplicit false

namespace DeliberationMatching

/-- A **deliberation-outcome table** consistent with the pseudometric `D`:
`out u v Ψ Υ` means that the deliberating pair `{u, v}` supports `Ψ` against `Υ`.
It is symmetric in the two voters; for distinct candidates exactly one of `Ψ`, `Υ` is
supported; and `Ψ` is supported whenever `d(u, Ψ) + d(v, Ψ) < d(u, Υ) + d(v, Υ)`.
On equality either outcome is allowed (a tie resolved by the instance).

arXiv:2511.00986v2, Section 2, p. 6 (PDF 8): "the pair collectively supports the alternative
with smaller total distance, or equivalently, Ψ wins against Υ if
d(u, Ψ) + d(v, Ψ) < d(u, Υ) + d(v, Υ). If equality holds, we handle the deliberation tie in any
consistent way that assigns the pair to exactly one of the two outcomes."

**Formalization Note.** The table records one outcome for every pair of voters (including
`u = v`) and every pair of distinct candidates; its value at `Ψ = Υ` is never used. -/
def IsDeliberationOutcome {V C : Type} (D : V ⊕ C → V ⊕ C → ℝ)
    (out : V → V → C → C → Prop) : Prop :=
  (∀ u v Ψ Υ, out u v Ψ Υ ↔ out v u Ψ Υ) ∧
  (∀ u v Ψ Υ, Ψ ≠ Υ → (out u v Ψ Υ ↔ ¬ out u v Υ Ψ)) ∧
  (∀ u v Ψ Υ, vcDist D u Ψ + vcDist D v Ψ < vcDist D u Υ + vcDist D v Υ → out u v Ψ Υ)

end DeliberationMatching


