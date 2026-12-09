-- Prove2me | Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
-- name    : perishable_inventory_stationary
-- status  : Definition
-- author  : @Ming Hu
-- created : 2026-11-25T01:12:03.025886+00:00
-- url     : https://prove2.me/theorems/5287356c-9d81-4d01-8e77-baa0b34b1368
-- title:
--   Stationary admissible policies for FIFO perishable inventory on a two-sided demand sequence
-- statement:
--   This file defines the stationary admissible policies to which Lemma 2 of the source paper applies, on top of `perishable_inventory_costs` and the dynamics in `perishable_inventory_dynamics`.
--
--   A **stationary admissible policy** for a demand law $\mu$ and shelf life $m$ consists of a probability space $(\Omega,\mathcal F,P)$ and, for every period $t\in\mathbb Z$,
--
--   1. a $\sigma$-algebra $\mathcal F_t$, increasing in $t$, describing the information available when the order of period $t$ is placed;
--   2. a demand $D_t$ with law $\mu$ that is $\mathcal F_{t+1}$-measurable and independent of $\mathcal F_t$;
--   3. a pre-order stock vector $x_t$ (stock by remaining life, as in the dynamics file) and a target $y_t$, both $\mathcal F_t$-measurable;
--   4. the FIFO dynamics with lost sales, $x_{t+1}=\text{ageStock}\bigl(\text{postOrder}(x_t,y_t),D_t\bigr)$;
--
--   and the joint law of the process $(x_t,y_t,D_t)_{t\in\mathbb Z}$ is invariant under every time shift $t\mapsto t+k$, $k\in\mathbb Z$.
--
--   For such a policy, the file defines the stock after ordering $Y_t=\sum_{k<m}\text{postOrder}(x_t,y_t)(k)$, the expiry $E_t$ at the end of period $t$ (the units of bucket $0$ left after demand), and the expected expiry per period $V=\mathbb E\,E_0$.
--
--   **Formalization Note** The structure is `StationaryPolicy μ m` with fields `𝓕` (a filtration indexed by $\mathbb Z$), `D`, `x`, `y`, the measurability and independence conditions, the dynamics `dyn`, and shift invariance `stationary`; the derived quantities are `StationaryPolicy.stock`, `StationaryPolicy.expiryAt` and `StationaryPolicy.meanExpiry`. The sample space lies in `Type`.
-- source:
--   M. Hu (2026), A 1.582 Guarantee for Base-Stock Policies in Perishable Inventory Systems with Lost Sales, working paper (manuscript of Nov 2026, not yet posted), Section 3.2 (stationary versions of policies on a two-sided sequence of i.i.d. demands, p. 8) and Lemma 1 (pp. 9-10).

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

/-! # Stationary admissible policies

Source: M. Hu (2026), "A 1.582 Guarantee for Base-Stock Policies in Perishable Inventory Systems
with Lost Sales", Section 3.2 (stationary versions of policies on a two-sided demand sequence) and
Lemma 1. -/

/-- A stationary admissible policy for i.i.d. demand with law `μ` and shelf life `m`, on a
two-sided sequence of periods `t ∈ ℤ`: demands `D t` with law `μ`, each known from period `t + 1`
on (`𝓕 (t + 1)`-measurable) and independent of the information `𝓕 t` available when the order of
period `t` is placed; a pre-order stock process `x t` (stock by remaining life, as in
`perishable_inventory_dynamics`) and a target process `y t`, both determined by `𝓕 t`; the FIFO
dynamics `x (t + 1) = ageStock m (postOrder m (x t) (y t)) (D t)` in every period; and a joint law
of the whole process `(x, y, D)` that is invariant under every time shift. -/
structure StationaryPolicy (μ : Measure ℝ) (m : ℕ) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [isProb : IsProbabilityMeasure P]
  𝓕 : Filtration ℤ mΩ
  D : ℤ → Ω → ℝ
  x : ℤ → Ω → ℕ → ℝ
  y : ℤ → Ω → ℝ
  meas_D : ∀ t, Measurable[𝓕 (t + 1)] (D t)
  law : ∀ t, P.map (D t) = μ
  indep : ∀ t, Indep (MeasurableSpace.comap (D t) inferInstance) (𝓕 t) P
  meas_x : ∀ t, Measurable[𝓕 t] (x t)
  meas_y : ∀ t, Measurable[𝓕 t] (y t)
  dyn : ∀ t ω, x (t + 1) ω = ageStock m (postOrder m (x t ω) (y t ω)) (D t ω)
  stationary : ∀ k : ℤ,
    P.map (fun ω (t : ℤ) => (x (t + k) ω, y (t + k) ω, D (t + k) ω)) =
      P.map (fun ω (t : ℤ) => (x t ω, y t ω, D t ω))

attribute [instance] StationaryPolicy.mΩ StationaryPolicy.isProb

/-- Post-order stock `Y_t` of a stationary policy in period `t`. -/
noncomputable def StationaryPolicy.stock {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m)
    (t : ℤ) (ω : π.Ω) : ℝ :=
  ∑ k ∈ Finset.range m, postOrder m (π.x t ω) (π.y t ω) k

/-- Units that expire at the end of period `t` under a stationary policy. -/
noncomputable def StationaryPolicy.expiryAt {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m)
    (t : ℤ) (ω : π.Ω) : ℝ :=
  leftover (postOrder m (π.x t ω) (π.y t ω)) (π.D t ω) 0

/-- Expected expiry per period `V = E E_0` of a stationary policy. -/
noncomputable def StationaryPolicy.meanExpiry {μ : Measure ℝ} {m : ℕ}
    (π : StationaryPolicy μ m) : ℝ :=
  ∫ ω, π.expiryAt 0 ω ∂π.P

end PerishableInventory


