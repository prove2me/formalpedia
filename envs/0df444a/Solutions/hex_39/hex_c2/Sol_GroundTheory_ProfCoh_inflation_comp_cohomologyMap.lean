-- Prove2me | solution 1 for GroundTheory.ProfCoh.inflation_comp_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:35:51.925059+00:00
-- url     : https://prove2.me/submissions/685383c7-acc0-4e65-8deb-9fa6337a9993

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Theorems.hex_3b.hex_c1.Thm_GroundTheory_ProfCoh_inflationCochains_comp_cochainsMap
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_a4.hex_50.Thm_GroundTheory_ProfCoh_invariantsTensorHom_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.invariantsTensorHom_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (U : OpenNormalSubgroup G) {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution {A A' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A']
    (f : A ⟶ A') (n : ℕ) :
    inflation A U n ≫ cohomologyMap f n =
      groupCohomology.map (MonoidHom.id _)
        ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map f) n ≫ inflation A' U n := by
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (inflationCochains_comp_cochainsMap U f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h
end GroundTheory.ProfCoh
