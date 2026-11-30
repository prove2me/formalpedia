-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.continuousAt_of_closed_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:19.371916+00:00
-- url     : https://prove2.me/submissions/2f48f677-d829-4528-a9dc-6828c9234bcc

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    {Γ : Set (X × Y)} (hΓ : IsClosed Γ) {ρ : Y → X} (hρ : ∀ y, (ρ y, y) ∈ Γ) {y₀ : Y}
    (h₀ : ∀ x, (x, y₀) ∈ Γ → x = ρ y₀) : ContinuousAt ρ y₀ := by
  intro W hW
  obtain ⟨O, hOW, hO, hO0⟩ := mem_nhds_iff.mp hW
  have hc : IsClosed (Prod.snd '' (Γ ∩ Prod.fst ⁻¹' Oᶜ)) :=
    isClosedMap_snd_of_compactSpace _ (hΓ.inter (hO.isClosed_compl.preimage continuous_fst))
  have hm : y₀ ∈ (Prod.snd '' (Γ ∩ Prod.fst ⁻¹' Oᶜ))ᶜ := by
    rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩
    exact h2 (by rw [show x = ρ y from h₀ x h1]; exact hO0)
  rw [mem_map]
  filter_upwards [hc.isOpen_compl.mem_nhds hm] with y hy
  by_contra h
  exact hy ⟨(ρ y, y), ⟨hρ y, fun h' => h (hOW h')⟩, rfl⟩
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
