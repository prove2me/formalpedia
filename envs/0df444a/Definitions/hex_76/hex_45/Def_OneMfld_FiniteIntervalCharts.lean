-- Prove2me | Definitions.hex_76.hex_45.Def_OneMfld_FiniteIntervalCharts
-- name    : OneMfld_FiniteIntervalCharts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T16:34:33.837823+00:00
-- url     : https://prove2.me/theorems/7645c4ea-09f9-4385-9fc5-27eac0eab685
-- title:
--   Finite Interval Charts
-- statement:
--   Definitions and structural lemmas for Finite Interval Charts, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/FiniteIntervalCharts.lean

import Mathlib
import Definitions.hex_20.hex_49.Def_OneMfld_IntervalCharts
import Definitions.hex_e5.hex_b7.Def_OneMfld_FinitelyCharted
set_option autoImplicit true
class FinitelyIntervalChartedSpace (M : Type*) [TopologicalSpace M] extends IntervalChartedSpace M where
  is_finite : Set.Finite atlas
variable
  {M : Type*}
  [TopologicalSpace M]
  [CompactSpace M]
@[instance_reducible] noncomputable def finitely_interval_charted (ht : IntervalChartedSpace M) : FinitelyIntervalChartedSpace M := by
  have c : { ht' : ChartedSpace NNReal M | Set.Finite ht'.atlas ∧ ht'.atlas ⊆ ht.atlas } := choose_charts
  rcases c with ⟨ ht', c1, c2 ⟩

  exact { ht' with
          is_finite := c1
        , is_interval := by
            intro x hx
            apply ht.is_interval
            apply c2
            exact hx
         }


