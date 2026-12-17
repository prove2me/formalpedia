-- Prove2me | Definitions.hex_b6.hex_08.Def_ParetoTiers_PublicProvision
-- name    : ParetoTiers_PublicProvision
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:44:07.450835+00:00
-- url     : https://prove2.me/theorems/b608acbb-0892-5e0f-8d97-69e8c510c8c5
-- title:
--   Public provision with heterogeneous quality (Section 4.3)
-- statement:
--   $v:[0,1]\to[0,1]$ continuously differentiable, (strictly) increasing, strictly concave, with $v(0)=0$; capacity $q_0\in(0,1)$. The feasible set is $\mathcal F=\{F\in\Delta([0,v(1)]): E_F[v^{-1}(Q)]\le q_0\}$ and the benchmark is uniform provision, $Q_0=v(q_0)$.
--
--   **Formalization Note** $v(0)=0$ is Section 2.1's standing assumption (Section 4.3 restates $v$ without it); it makes $v^{-1}$ defined on all of $[0,v(1)]$. $v^{-1}(y)$ is computed as $\inf(\{q\in[0,1]: y\le v(q)\}\cup\{1\})$, the inverse of $v$ on $[0,v(1)]$; it is monotone and bounded, so $E_F[v^{-1}(Q)]$ is a genuine integral.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Section 4.3, pp. 21–22

import Mathlib
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework

namespace ParetoTiers

/-!
# Public provision with heterogeneous quality (Section 4.3)

Kang and Dworczak, *Pareto-Improving Pricing: Why 3 Is Better Than 2*, arXiv:2609.22652v1,
Section 4.3 (pp. 21–22, PDF 22–23).

Physical quality `q ∈ [0,1]`, effective quality `Q = v(q)` with `v : [0,1] → [0,1]` continuously
differentiable, increasing and strictly concave; capacity `q0 ∈ (0,1)` per capita. The feasible set
is `𝓕 = {F ∈ Δ([0, v(1)]) : E_F[v⁻¹(Q)] ≤ q0}` and the equity benchmark is uniform provision,
`Q0 = v(q0)`.

**Formalization Note.**
* `IsProvisionQuality v` carries Section 4.3's assumptions on `[0,1]` plus `v(0) = 0`, the
  standing assumption of Section 2.1 (p. 6): Section 4.3 restates `v` without it, but `v⁻¹` must be
  defined on all of `[0, v(1)]`, the range of `Q` in `Δ([0, v(1)])`, and `v(0) = 0` is what makes it so.
* `provisionInv v y = inf ({q ∈ [0,1] : y ≤ v(q)} ∪ {1})`. For `y ∈ [0, v(1)] = [v(0), v(1)]` the
  continuous, strictly increasing `v` gives the unique `q ∈ [0,1]` with `v(q) = y`, i.e. `v⁻¹(y)`.
  The function is nondecreasing on `ℝ`, hence measurable, and bounded in `[0,1]`, so
  `E_F[v⁻¹(Q)] = ∫ v⁻¹ dF` is a genuine (never junk) integral for every probability measure `F`.
* `Δ([0, v(1)])`: a probability measure on `ℝ` with no mass outside `[0, v(1)]`.
-/

open MeasureTheory Set

/-- Section 4.3 (p. 21) with Section 2.1's `v(0) = 0`: `v : [0,1] → [0,1]` continuously
differentiable, (strictly) increasing, strictly concave. -/
structure IsProvisionQuality (v : ℝ → ℝ) : Prop where
  maps_to : ∀ q ∈ Icc (0 : ℝ) 1, v q ∈ Icc (0 : ℝ) 1
  contDiff : ContDiffOn ℝ 1 v (Icc 0 1)
  strictMono : StrictMonoOn v (Icc 0 1)
  strictConcave : StrictConcaveOn ℝ (Icc 0 1) v
  map_zero : v 0 = 0

/-- `v⁻¹ : [0, v(1)] → [0,1]`, the physical quality needed for effective quality `y`. -/
noncomputable def provisionInv (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf (insert 1 {q ∈ Icc (0 : ℝ) 1 | y ≤ v q})

/-- The feasible set `{F ∈ Δ([0, v(1)]) : E_F[v⁻¹(Q)] ≤ q0}` (p. 21). -/
def provisionFeasible (v : ℝ → ℝ) (q0 : ℝ) : Set (Measure ℝ) :=
  {F | IsProbabilityMeasure F ∧ F (Icc 0 (v 1))ᶜ = 0 ∧ ∫ y, provisionInv v y ∂F ≤ q0}

end ParetoTiers


