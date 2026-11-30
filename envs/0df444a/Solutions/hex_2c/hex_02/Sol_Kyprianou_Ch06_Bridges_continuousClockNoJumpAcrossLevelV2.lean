-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.continuousClockNoJumpAcrossLevelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:37:21.46429+00:00
-- url     : https://prove2.me/submissions/5d513294-ae31-4161-9639-d79123660d3b

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Order.Monotone
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- A continuous clock cannot cross a fixed level by a jump at the first
strict inverse time. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (n t : NNReal) (h : Continuous (fun u => L u w))
    (hnt : n ≤ t) (hb : ∀ v, v < t → L v w ≤ L n w) :
    L t w ≤ L n w := by
  rcases lt_or_eq_of_le hnt with hnt | rfl
  · have ht : 0 < t := lt_of_le_of_lt zero_le hnt
    haveI : (nhdsWithin t (Iio t)).NeBot := nhdsWithin_Iio_neBot' (b := t) (c := t) ⟨(0 : NNReal), ht⟩ le_rfl
    have hlim : Tendsto (fun u => L u w) (nhdsWithin t (Iio t)) (𝓝 (L t w)) :=
      h.continuousAt.continuousWithinAt
    apply isClosed_Iic.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Iio t)] with v hv
    exact hb v hv
  · exact le_rfl
