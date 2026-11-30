-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_resTensorHom_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:36:36.909604+00:00
-- url     : https://prove2.me/submissions/2061642a-6c6c-4c5e-974a-e517158b11db

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Theorems.hex_1e.hex_0c.Thm_GroundTheory_ProfCoh_partialProd_comp_monoidHom
import Theorems.hex_0b.hex_b0.Thm_GroundTheory_ProfCoh_cocycles_ext
import Theorems.hex_ec.hex_48.Thm_GroundTheory_ProfCoh_cohomology_induction_on
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable (φ : H →* G) (hφ : Continuous φ) {A B : Rep.{u} k G} {A' B' : Rep.{u} k H}
  [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep A'] [IsDiscreteRep B'] {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : Rep.res φ A ⟶ A') (g : Rep.res φ B ⟶ B')
    (h : p + q = n) (x : cohomology A p) (y : cohomology B q) :
    cohomologyMapAlong φ hφ (resTensorHom φ f g) n (cup h x y) =
      cup h (cohomologyMapAlong φ hφ f p x) (cohomologyMapAlong φ hφ g q y) := by
  induction x using cohomology_induction_on with | h x => ?_
  induction y using cohomology_induction_on with | h y => ?_
  rw [cup_cohomologyπ, cohomologyMapAlong_cohomologyπ, cohomologyMapAlong_cohomologyπ,
    cohomologyMapAlong_cohomologyπ, cup_cohomologyπ]
  congr 1
  apply cocycles_ext
  rw [cochainOf_cocycleι_cocyclesMapAlong, cocycleι_cupCocycles, cocycleι_cupCocycles,
    cochainOf_cupLocallyConstant, cochainOf_cupLocallyConstant,
    cochainOf_cocycleι_cocyclesMapAlong, cochainOf_cocycleι_cocyclesMapAlong]
  funext s
  rw [cupCochain_apply, cupCochain_apply, resTensorHom_tmul, partialProd_comp_monoidHom]
  exact congrArg (TensorProduct.tmul k _) (Rep.hom_comm_apply g _ _)
end GroundTheory.ProfCoh
