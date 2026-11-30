-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyMapAlong_comp_homologyMap_cochainsComplex__10ee7ad3b56e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:16.28813+00:00
-- url     : https://prove2.me/submissions/95152ad3-a976-4beb-8986-c9b062adc5c4

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Theorems.hex_f2.hex_37.Thm_P2M_GroundTheory_ProfCoh_cochainsMapAlong_comp_cochainsComplex__7ee4226fdf6b
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_c1.hex_aa.Thm_GroundTheory_ProfCoh_cochainsMapAlong_comp
import Theorems.hex_d9.hex_54.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id_comp
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_f7.hex_ab.Thm_P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_e4.hex_8d.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_comp
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


attribute [reassoc] GroundTheory.ProfCoh.cochainsMapAlong_comp_cochainsComplexι
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [reassoc] GroundTheory.ProfCoh.cochainsMapAlong_comp
attribute [reassoc] GroundTheory.ProfCoh.cochainsMapAlong_id_comp
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [reassoc] GroundTheory.ProfCoh.cohomologyπ_cohomologyMapAlong
attribute [elementwise] GroundTheory.ProfCoh.cohomologyπ_cohomologyMapAlong
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [reassoc] GroundTheory.ProfCoh.cohomologyMapAlong_comp
attribute [reassoc] GroundTheory.ProfCoh.cohomologyMapAlong_id_comp

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    cohomologyMapAlong φ hφ f n ≫ (HomologicalComplex.homologyMap (cochainsComplexι B) n :
        cohomology B n ⟶ groupCohomology B n) =
      (HomologicalComplex.homologyMap (cochainsComplexι A) n :
        cohomology A n ⟶ groupCohomology A n) ≫ groupCohomology.map φ f n := by
  have h := congrArg (fun ψ => HomologicalComplex.homologyMap ψ n)
    (cochainsMapAlong_comp_cochainsComplexι φ hφ f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h
end GroundTheory.ProfCoh
