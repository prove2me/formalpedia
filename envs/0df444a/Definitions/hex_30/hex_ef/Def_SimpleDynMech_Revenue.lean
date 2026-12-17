-- Prove2me | Definitions.hex_30.hex_ef.Def_SimpleDynMech_Revenue
-- name    : SimpleDynMech_Revenue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:46.023483+00:00
-- url     : https://prove2.me/theorems/30ef09fd-7bde-5ed4-bdfc-a4b273fc9de8
-- title:
--   Present-buyer densities (f*), revenue (rev) and the feasible set of (RM)
-- statement:
--   The density of buyers present in period $t$ is $f^*_1=f_1$, $f^*_t(v)=f_t(v)+f^*_{t-1}(v)(1-r_{t-1}(v))$. The **revenue** is $\mathrm{rev}(M)=\sum_{t=1}^T\int_{[0,1]}p_t f^*_t\,d\mu$ and the mass sold is $\sum_{t=1}^T\int_{[0,1]}r_t f^*_t\,d\mu$. A mechanism is **feasible** for problem (RM) if $r_t,p_t$ are $\mu$-a.e. measurable on $[0,1]$ (so that these integrals are defined), it is incentive compatible, it satisfies voluntary participation, and the mass sold is at most $I$.
-- source:
--   Correa, Cristi and Vargas Koch, The Simplicity of Optimal Dynamic Mechanisms, arXiv:2410.11738v1, Section 2, pp. 10–11

import Mathlib
import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism

namespace SimpleDynMech

/-!
# Present-buyer densities (f*), revenue (rev) and the feasible set of (RM)

Correa, Cristi and Vargas Koch, *The Simplicity of Optimal Dynamic Mechanisms*,
arXiv:2410.11738v1, Section 2, pp. 10–11: (f*), (rev) and problem (RM).

**Formalization Note.**
* Periods are `t = 0, …, T-1`. `presentDensity M t` is the paper's `f*_{t+1}`:
  `f*_1 = f_1`, `f*_t(v) = f_t(v) + f*_{t-1}(v) (1 − r_{t-1}(v))`.
* `revenue M = Σ_{t<T} ∫_{[0,1]} p_t f*_t dμ` (rev) and
  `sold M = Σ_{t<T} ∫_{[0,1]} r_t f*_t dμ` (the left side of the inventory constraint of (RM)).
* `IsAEMeasurableMech M`: every `r_t`, `p_t` (`t < T`) is a.e.-measurable for `μ` on `[0,1]`.
  The paper's integrals presuppose this; it is the weakest condition under which they are
  defined. With it, the integrands are bounded by `Σ_j f_j` and hence integrable, so the
  Bochner integrals are the true integrals (no junk value `0`).
* `IsFeasible M` is the feasible set of (RM) (p. 11): (f*) and (U) are definitions here;
  the constraints are measurability, (IC), (VP) and `sold M ≤ I`. -/

open MeasureTheory Set

/-- The density `f*_t` of the buyers present in period `t` (recursion (f*), p. 11). -/
noncomputable def presentDensity {m : Market} (M : Mechanism m) : ℕ → ℝ → ℝ
  | 0 => m.f 0
  | t + 1 => fun v => m.f (t + 1) v + presentDensity M t v * (1 - M.r t v)

/-- Revenue (rev), p. 10: `Σ_{t<T} ∫_{[0,1]} p_t(v) f*_t(v) dμ(v)`. -/
noncomputable def revenue {m : Market} (M : Mechanism m) : ℝ :=
  ∑ t ∈ Finset.range m.T, ∫ v in Icc (0 : ℝ) 1, M.p t v * presentDensity M t v ∂m.μ

/-- Mass of goods sold, `Σ_{t<T} ∫_{[0,1]} r_t(v) f*_t(v) dμ(v)` (inventory constraint of (RM),
p. 11). -/
noncomputable def sold {m : Market} (M : Mechanism m) : ℝ :=
  ∑ t ∈ Finset.range m.T, ∫ v in Icc (0 : ℝ) 1, M.r t v * presentDensity M t v ∂m.μ

/-- The allocation and payment functions are `μ`-a.e. measurable on `[0,1]`, so that (rev) and the
inventory constraint are defined. -/
def IsAEMeasurableMech {m : Market} (M : Mechanism m) : Prop :=
  ∀ t < m.T, AEMeasurable (M.r t) (m.μ.restrict (Icc (0 : ℝ) 1)) ∧
    AEMeasurable (M.p t) (m.μ.restrict (Icc (0 : ℝ) 1))

/-- Feasibility in problem (RM), p. 11: (IC), (VP) and the inventory constraint `sold ≤ I`
(with the measurability that makes the integrals defined). -/
def IsFeasible {m : Market} (M : Mechanism m) : Prop :=
  IsAEMeasurableMech M ∧ IsIC M ∧ IsVP M ∧ sold M ≤ m.I

end SimpleDynMech


