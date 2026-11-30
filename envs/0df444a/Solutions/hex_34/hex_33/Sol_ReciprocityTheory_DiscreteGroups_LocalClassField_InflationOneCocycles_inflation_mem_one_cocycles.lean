-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.inflation_mem_one_cocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:52:35.549064+00:00
-- url     : https://prove2.me/submissions/23f0dbef-a3fc-49d2-9036-226be3d2193d

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_de.hex_b8.Def_ReciprocityTheory_GroupCohomology_LengthKerEqCoker
import Definitions.hex_1b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnramA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
noncomputable section
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (rho : Representation R G M)
variable {N rho}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles
theorem _root_.solution (hN : ∀ σ ∈ N, ∀ m, rho σ m = m) (c' : G ⧸ N → M) (hc : c' ∈ ReciprocityTheory.Gal.Z1 (qRho N rho hN)) :
    (fun g : G => c' (QuotientGroup.mk g)) ∈ Z1 rho :=
  ⟨hc.1.comp QuotientGroup.continuous_mk, fun g h => hc.2 (QuotientGroup.mk g) (QuotientGroup.mk h)⟩
end ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles
