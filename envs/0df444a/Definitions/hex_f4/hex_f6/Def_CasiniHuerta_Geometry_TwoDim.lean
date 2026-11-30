-- Prove2me | Definitions.hex_f4.hex_f6.Def_CasiniHuerta_Geometry_TwoDim
-- name    : CasiniHuerta_Geometry_TwoDim
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:18.605247+00:00
-- url     : https://prove2.me/theorems/f4f66039-bbfe-5615-929a-ad0a1b71ea7e
-- title:
--   Two-dimensional boundary form and entropy with cutoff for unions of intervals
-- statement:
--   In two space-time dimensions the boundaries of the spatial sets are finite point sets with counting measure, and the outward normal is $-1$ at a left endpoint and $+1$ at a right endpoint.
--
--   1. For a finite union $X = \bigcup_i(a_i,b_i)$ of open intervals, $\partial X$ consists of the points $a_i$ (normal $-1$) and $b_i$ (normal $+1$).
--   2. For gaps larger than $2\epsilon$, the cutoff complement is $-X_\epsilon = (-\infty, a_1-\epsilon)\cup\bigcup_i(b_i+\epsilon, a_{i+1}-\epsilon)\cup(b_p+\epsilon,\infty)$, with right endpoints $a_i - \epsilon$ (normal $+1$) and left endpoints $b_i + \epsilon$ (normal $-1$); each half-line has one endpoint.
--   3. The boundary form (27) in $D=2$ is $I_2(P,Q) = \sum_{p\in P}\sum_{q\in Q}H(|p-q|)\,n_p\,n_q$.
--   4. The entropy with cutoff (29) is $S_\epsilon(X) = \tfrac12 I_2(\partial X, \partial(-X_\epsilon))$.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eq. (27); p. 6 (PDF 6), Eq. (29) and Section 4.1

import Mathlib

namespace CasiniHuerta.Geometry

/-- The oriented boundary `∂X` of a finite union of open intervals `X = ⋃ (a_i, b_i)` (given by its
endpoint pairs), as (point, outward normal) pairs: `(a_i, -1)` and `(b_i, +1)`. -/
noncomputable def boundaryPts (X : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  X.image (fun x => (x.1, -1)) ∪ X.image (fun x => (x.2, 1))

/-- The oriented boundary of the cutoff complement `-X_ε`, arXiv:0812.1773v2, Eq. (29), p. 6, for
`X = ⋃ (a_i, b_i)` with gaps larger than `2ε`:
`-X_ε = (-∞, a₁ - ε) ∪ ⋃ (b_i + ε, a_{i+1} - ε) ∪ (b_p + ε, ∞)`, whose endpoints are the right
endpoints `a_i - ε` (normal `+1`) and the left endpoints `b_i + ε` (normal `-1`); each half-line
has one endpoint. -/
noncomputable def cutoffBoundaryPts (X : Finset (ℝ × ℝ)) (ε : ℝ) : Finset (ℝ × ℝ) :=
  X.image (fun x => (x.1 - ε, 1)) ∪ X.image (fun x => (x.2 + ε, -1))

/-- The two-dimensional case of the boundary form (27), arXiv:0812.1773v2, p. 5: the boundaries
are finite point sets with counting measure and normals `±1`,
`I₂(P, Q) = ∑_{p ∈ P} ∑_{q ∈ Q} H(|p - q|) n_p n_q`. -/
def endpointForm (H : ℝ → ℝ) (P Q : Finset (ℝ × ℝ)) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ Q, H |p.1 - q.1| * p.2 * q.2

/-- The two-dimensional extensive entropy with cutoff, arXiv:0812.1773v2, Eqs. (27), (29), p. 6:
`S_ε(X) = (1/2) I₂(X, -X_ε)`. -/
noncomputable def intervalCutoffEntropy (H : ℝ → ℝ) (X : Finset (ℝ × ℝ)) (ε : ℝ) : ℝ :=
  (1 / 2) * endpointForm H (boundaryPts X) (cutoffBoundaryPts X ε)

end CasiniHuerta.Geometry


