-- Prove2me | solution 1 for BorsukRetracts.isAE_of_isRetract
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:17:23.746332+00:00
-- url     : https://prove2.me/submissions/b67953f9-df48-4a4f-88fc-f8af540ef27c

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
universe u v
namespace BorsukRetracts
theorem _root_.solution {K : ∀ (X : Type u), [TopologicalSpace X] → Prop}
    {Y : Type v} [TopologicalSpace Y] (hY : IsAE K Y)
    {A : Set Y} (hA : IsRetract A) : IsAE K A := by
  obtain ⟨r, hr⟩ := hA
  intro X _ hK B hB f
  obtain ⟨F, hF⟩ := hY X hK B hB ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp f)
  refine ⟨r.comp F, fun a => ?_⟩
  rw [ContinuousMap.comp_apply, hF]
  exact hr (f a)
end BorsukRetracts
