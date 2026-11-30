-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.PrimLocPf.affine_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:24.263084+00:00
-- url     : https://prove2.me/submissions/a3a47b32-ef8a-4c4a-8630-3906dca82979

import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Theorems.hex_bf.hex_52.Thm_LateralTheory_EtaleFoundations_PrimLocPf_isUnit_of_basicOpen_top
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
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
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocPf
namespace LateralTheory.EtaleFoundations.PrimLocPf
theorem _root_.solution (U : Scheme.{0}) (s : Γ(U, ⊤)) (y : U) (hy : y ∈ U.basicOpen s) :
    ∃ (V : Scheme.{0}) (g : V ⟶ U), IsAffine V ∧ Etale g ∧ y ∈ Set.range g ∧
      IsUnit (g.appTop.hom s) := by
  obtain ⟨W, hWa, hyW, hW⟩ : ∃ W : U.Opens, IsAffineOpen W ∧ y ∈ W ∧ W ≤ U.basicOpen s :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens) hy
  refine ⟨W, Scheme.Opens.ι W, hWa, inferInstance, by simpa using hyW, ?_⟩
  apply isUnit_of_basicOpen_top
  rw [← Scheme.preimage_basicOpen_top]
  ext z
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  exact hW (by have h := Set.mem_range_self (f := W.ι) z; simpa using h)
end LateralTheory.EtaleFoundations.PrimLocPf
