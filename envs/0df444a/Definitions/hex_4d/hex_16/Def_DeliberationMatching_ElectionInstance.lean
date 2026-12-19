-- Prove2me | Definitions.hex_4d.hex_16.Def_DeliberationMatching_ElectionInstance
-- name    : DeliberationMatching_ElectionInstance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:10.828041+00:00
-- url     : https://prove2.me/theorems/4d161187-833f-5dec-bbae-6b5e2d6ed7c7
-- title:
--   Election instance: pseudometric on voters and candidates, consistency, $\Psi\Upsilon$ and social cost
-- statement:
--   Voters $V$ and candidates $C$ are points of one latent space: a **pseudometric** $d$ on $V\sqcup C$ ($d(x,x)=0$, symmetric, triangle inequality; distinct points may be at distance $0$). The rankings of an election (the published `PctDistortion.Election`: each voter has a strict total order on $C$) are **consistent** with $d$ if $\Psi\succ_v\Upsilon$ implies $d(v,\Psi)\le d(v,\Upsilon)$. For candidates $\Psi,\Upsilon$, $\Psi\Upsilon$ is the set of voters ranking $\Psi$ above $\Upsilon$, and the **social cost** of $\Psi$ is $SC(\Psi)=\sum_{v\in V}d(v,\Psi)$.
--
--   **Formalization Note** A pseudometric rather than a metric with distinct points: the paper's own instances put two voters at one point (Theorem 4.3) and co-locate two candidates (Example 5.15, footnote 7). A voter with $d(v,\Psi)=d(v,\Upsilon)$ is counted in exactly one of $\Psi\Upsilon$, $\Upsilon\Psi$ because rankings are strict, as the paper prescribes ("we handle them in any consistent way that counts each tied voter toward exactly one of ΨΥ, ΥΨ").
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Section 2, p. 5 (PDF 7)

import Mathlib
import Definitions.hex_12.hex_27.Def_PctDistortion_Election

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- `D` is a **pseudometric** on the type `α`: `D x x = 0`, `D` is symmetric and satisfies the
triangle inequality (nonnegativity follows). Distinct points may be at distance `0`.

Munagala, Ye, Zhang, *Deliberation via Matching*, arXiv:2511.00986v2, Section 2, p. 5 (PDF 7):
"a ranking over the candidates that is consistent with an underlying latent metric space
(M, d) that contains both voters and candidates as points".

**Formalization Note.** Voters and candidates are the points of `V ⊕ C`; the paper's own
instances put two voters at one point (Theorem 4.3) and two candidates at one point
(Example 5.15, footnote 7), so the latent space is a pseudometric on `V ⊕ C`. -/
def IsPseudometric {α : Type} (D : α → α → ℝ) : Prop :=
  (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x) ∧ (∀ x y z, D x z ≤ D x y + D y z)

/-- The voter–candidate distance `d(v, c)` read off a pseudometric `D` on `V ⊕ C`. -/
def vcDist {V C : Type} (D : V ⊕ C → V ⊕ C → ℝ) (v : V) (c : C) : ℝ :=
  D (Sum.inl v) (Sum.inr c)

/-- The rankings of the election `E` are **consistent** with `D`: if `v` ranks `c` above `c'`
then `d(v, c) ≤ d(v, c')`.

arXiv:2511.00986v2, Section 2, p. 5 (PDF 7): "If v ranks candidate Ψ higher than Υ, then
d(v, Ψ) ⩽ d(v, Υ)." A voter with `d(v, Ψ) = d(v, Υ)` is counted toward exactly one of
`ΨΥ`, `ΥΨ` because `E`'s rankings are strict total orders. -/
def Consistent {V C : Type} (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) : Prop :=
  ∀ v c c', E.prefers v c c' → vcDist D v c ≤ vcDist D v c'

open scoped Classical in
/-- `ΨΥ`: the set of voters who rank `Ψ` above `Υ`. -/
noncomputable def prefSet {V C : Type} [Fintype V] (E : Election V C) (Ψ Υ : C) : Finset V :=
  Finset.univ.filter (fun v => E.prefers v Ψ Υ)

/-- The **social cost** `SC(Ψ) = Σ_{v ∈ V} d(v, Ψ)`.

arXiv:2511.00986v2, Section 2, p. 5 (PDF 7). -/
noncomputable def socialCost {V C : Type} [Fintype V] (D : V ⊕ C → V ⊕ C → ℝ) (c : C) : ℝ :=
  ∑ v, vcDist D v c

end DeliberationMatching


