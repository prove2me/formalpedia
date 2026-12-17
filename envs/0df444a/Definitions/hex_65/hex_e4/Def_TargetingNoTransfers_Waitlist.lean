-- Prove2me | Definitions.hex_65.hex_e4.Def_TargetingNoTransfers_Waitlist
-- name    : TargetingNoTransfers_Waitlist
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:40:45.908254+00:00
-- url     : https://prove2.me/theorems/65e4ce50-aa4e-54a8-b5f2-4b1256e08eac
-- title:
--   The stationary waitlist model (Appendix A): paths, (O''), (IC''), (S''), the reduced form (24) and permanent assignment
-- statement:
--   * One-period assignments $A=\{\emptyset,1,\dots,N\}$ and paths $a=(a_0,a_1,\dots)\in A^{\mathbb N_0}$; $\sum_t\delta^tv_{a_t}$ is the lifetime utility, $v_\emptyset=0$.
--   * A **stationary allocation rule** $z:V\to\Delta(A^{\mathbb N_0})$ is feasible if (IC'') $E_{a\sim z(v)}[\sum_t\delta^tv_{a_t}]\ge E_{a\sim z(v')}[\sum_t\delta^tv_{a_t}]$ for all $v,v'\in V$ and (S'') $\sum_t\delta^t\int P_{z(v)}(a_t=i)\,dF(v)\le s_i$ for every $i$; its welfare is (O'') $\int E_{a\sim z(v)}[\sum_t\delta^tv_{a_t}]\,dF(v)$.
--   * The **reduced form** (24): $y_i(v)=E_{a\sim z(v)}[\sum_t\delta^t\mathbf 1\{a_t=i\}]$.
--   * **Permanent assignment**: the law putting mass $(1-\delta)y_i(v)$ on the constant path $(i,i,\dots)$ and $1-(1-\delta)\sum_iy_i(v)$ on $(\emptyset,\emptyset,\dots)$.
--
--   **Formalization Note** $A$ is $\{0,\dots,N\}$ with $0=\emptyset$; $z$ is a Markov kernel (measurable in $v$, so the integrals over $F$ exist), with $z(v)$ a probability measure for $v\in V$.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Appendix A, pp. 40–42

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1

open MeasureTheory

namespace TargetingNoTransfers

/-!
# The stationary waitlist model (Appendix A)

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Appendix A (pp. 40–42):
assignment paths, (O''), (IC''), (S''), the reduced form (24) and the permanent-assignment
rule of Proposition 9.

**Formalization Note.**
* One-period assignments `A = {∅, 1, …, N}` are `Fin (N + 1)`: `0` is `∅` (no good) and `i.succ`
  is good `i`. A contingent lifetime path is `a : ℕ → Fin (N + 1)` (product σ-algebra).
* A stationary allocation rule `z : V → Δ(A^{ℕ₀})` is a Markov kernel-valued map; it is a
  `ProbabilityTheory.Kernel` (so that `v ↦ E_{a∼z(v)}[·]` is measurable and the integrals over
  `F` exist), with `z(v)` a probability measure for every `v ∈ V`.
* `pathValue δ v a = ∑_t δ^t v_{a_t}`, `v_∅ = 0`; for `δ ∈ [0, 1)` and bounded `V` the series
  converges absolutely.
* (IC'') compares, for the true type `v`, the expected lifetime utility from `z(v)` and from
  `z(v')`, for all `v, v' ∈ V`; (S'') is `∑_t δ^t ∫ P_{z(v)}(a_t = i) dF(v) ≤ s_i`.
* `permanentAssign δ y v = ∑_i (1 − δ) y_i(v) · δ_{(i,i,…)} + (1 − (1 − δ)∑_i y_i(v)) · δ_{(∅,∅,…)}`
  is the rule of Proposition 9's converse (a probability measure when `y(v) ≥ 0` and (26)).
-/

/-- `v_a` for a one-period assignment `a` (`v_∅ = 0`). -/
def slotValue {N : ℕ} (v : Pt N) (a : Fin (N + 1)) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 0 (fun i => v i) a

/-- Lifetime utility `∑_t δ^t v_{a_t}` of the path `a`. -/
noncomputable def pathValue {N : ℕ} (δ : ℝ) (v : Pt N) (a : ℕ → Fin (N + 1)) : ℝ :=
  ∑' t, δ ^ t * slotValue v (a t)

/-- Expected lifetime utility `E_{a∼z(v')}[∑_t δ^t v_{a_t}]` of type `v` reporting `v'`. -/
noncomputable def lifetimeUtil {N : ℕ} (δ : ℝ) (z : ProbabilityTheory.Kernel (Pt N) (ℕ → Fin (N + 1)))
    (v v' : Pt N) : ℝ :=
  ∫ a, pathValue δ v a ∂(z v')

/-- Feasibility of a stationary rule: probability laws on `V`, (IC'') and (S''). -/
def FeasibleWait {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) (s : Pt N) (δ : ℝ)
    (z : ProbabilityTheory.Kernel (Pt N) (ℕ → Fin (N + 1))) : Prop :=
  (∀ v ∈ V, IsProbabilityMeasure (z v)) ∧
    (∀ v ∈ V, ∀ v' ∈ V, lifetimeUtil δ z v v' ≤ lifetimeUtil δ z v v) ∧
    ∀ i : Fin N, ∑' t, δ ^ t * ∫ v, ((z v) {a | a t = i.succ}).toReal ∂F ≤ s i

/-- Steady-state welfare (O''). -/
noncomputable def welfareWait {N : ℕ} (F : Measure (Pt N)) (δ : ℝ)
    (z : ProbabilityTheory.Kernel (Pt N) (ℕ → Fin (N + 1))) : ℝ :=
  ∫ v, lifetimeUtil δ z v v ∂F

/-- The reduced form (24): `y_i(v) = E_{a∼z(v)}[∑_t δ^t 1{a_t = i}]`. -/
noncomputable def reducedForm {N : ℕ} (δ : ℝ)
    (z : ProbabilityTheory.Kernel (Pt N) (ℕ → Fin (N + 1))) (v : Pt N) : Pt N :=
  mk (fun i => ∫ a, ∑' t, δ ^ t * (if a t = i.succ then (1 : ℝ) else 0) ∂(z v))

/-- The rule assigning type `v` permanently to good `i` with probability `(1 − δ) y_i(v)` and to
no good with the remaining probability. -/
noncomputable def permanentAssign {N : ℕ} (δ : ℝ) (y : Pt N → Pt N) (v : Pt N) :
    Measure (ℕ → Fin (N + 1)) :=
  (∑ i : Fin N, ENNReal.ofReal ((1 - δ) * y v i) • Measure.dirac (fun _ : ℕ => i.succ)) +
    ENNReal.ofReal (1 - (1 - δ) * ∑ i, y v i) • Measure.dirac (fun _ : ℕ => (0 : Fin (N + 1)))

end TargetingNoTransfers


