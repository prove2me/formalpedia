-- Prove2me | Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel
-- name    : ShapleyFair_CappedModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:32.233488+00:00
-- url     : https://prove2.me/theorems/cdec52a1-3182-5555-bd31-d30dc01136f7
-- title:
--   Capped concave demands and capped temporary bundles
-- statement:
--   Capped data assign each agent a strictly positive demand of at most one for every item and require $v_i(x)=v_i(\min\{x,d_i\})$. Aggregate demand is $\sum_i d_i(e)$ and $D$ is its maximum over items. Capped temporary bundles truncate the welfare-maximizing temporary bundles coordinatewise by demand. The bundle also defines the exponentially separated single-item family used in Theorem 3.6.
-- source:
--   arXiv:2606.16743v1, Section 3.2, pp. 11-12

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- Capped concave data from Section 3.2. -/
structure CappedData {n m : ℕ} (I : Instance n m) where
  demand : Fin n → Bundle m
  demand_pos : ∀ i e, 0 < demand i e
  demand_le_one : ∀ i e, demand i e ≤ 1
  capped : ∀ i x, InCube x →
    I.value i x = I.value i (fun e => min (x e) (demand i e))

def aggregateDemand {n m : ℕ} {I : Instance n m} (C : CappedData I) (e : Fin m) : ℝ :=
  ∑ i, C.demand i e

/-- The paper's `D = max_e Σ_i d_i(e)`, represented by the supremum of the finite range. -/
def maxAggregateDemand {n m : ℕ} {I : Instance n m} (C : CappedData I) : ℝ :=
  sSup (Set.range (aggregateDemand C))

def DemandsExceedSupply {n m : ℕ} {I : Instance n m} (C : CappedData I) : Prop :=
  ∀ e, 1 < aggregateDemand C e

/-- The repaired capped temporary bundle: truncate the welfare-maximizing bundle by demand. -/
def cappedTemporary {n m : ℕ} {I : Instance n m} (C : CappedData I)
    (X : Finset (Fin n) → Allocation n m) (π : Equiv.Perm (Fin n)) (i : Fin n) : Bundle m :=
  fun e => min (temporaryBundle X π i e) (C.demand i e)

def expectedCappedTemporary {n m : ℕ} {I : Instance n m} (C : CappedData I)
    (X : Finset (Fin n) → Allocation n m) (i : Fin n) : Bundle m := fun e =>
  (∑ π : Equiv.Perm (Fin n), cappedTemporary C X π i e) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- The explicit exponentially separated single-item capped-linear family from Theorem 3.6. -/
def exponentialCappedInstance (n K : ℕ) (β : ℝ) : Instance n 1 where
  value i x := β ^ (n - i.1) * min (x 0) (1 / (K : ℝ))

end ShapleyFair


