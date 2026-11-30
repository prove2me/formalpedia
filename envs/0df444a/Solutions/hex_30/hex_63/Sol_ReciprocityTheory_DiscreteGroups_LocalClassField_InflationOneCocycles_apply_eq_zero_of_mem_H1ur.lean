-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.apply_eq_zero_of_mem_H1ur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:46:39.57305+00:00
-- url     : https://prove2.me/submissions/6ce8f8d9-ec7b-4223-9190-b36e03b2e697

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
theorem _root_.solution (hN : ∀ σ ∈ N, ∀ m, rho σ m = m) (c : Z1 rho)
    (hc : (Submodule.Quotient.mk c : H1 rho) ∈ H1ur rho N) (σ : G) (hσ : σ ∈ N) : c.1 σ = 0 := by
  have h1 : (Submodule.Quotient.mk (restrictCocycles1 rho N.subtype continuous_subtype_val c) : H1 (rho.comp N.subtype)) = 0 := hc
  rw [Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨m, hm⟩ := (mem_contCoboundaries1 _ _).1 h1
  have h3 : c.1 σ = rho σ m - m := hm ⟨σ, hσ⟩
  rw [h3, hN σ hσ, sub_self]
end ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles
