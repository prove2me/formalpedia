-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.conePf.isTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:40:14.090143+00:00
-- url     : https://prove2.me/submissions/c571ce7f-3949-4c97-b373-ad59a8cdc95b

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Theorems.hex_d1.hex_21.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_fst_comp_lift
import Theorems.hex_b9.hex_c8.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_snd_comp_lift
import Theorems.hex_86.hex_2b.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_lift_comp_inr_incl
import Theorems.hex_0b.hex_55.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_pairing_lift_comp_inl_incl
import Theorems.hex_49.hex_0f.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_tensor_fst_proj_res_comm
import Theorems.hex_fc.hex_5d.Thm_LateralTheory_EtaleFoundations_conePf_etale_mapping_cone_tensor_snd_proj_res_comm
import Theorems.hex_48.hex_7e.Thm_LateralTheory_EtaleFoundations_conePf_decomp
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
namespace LateralTheory.EtaleFoundations.conePf
theorem _root_.solution (hc : τ.Compat τ' f (𝟙 J) u) (hτ : τ.IsTensor) (hτ' : τ'.IsTensor) : (σ τ τ' f u hc).IsTensor := by
  constructor
  · intro U w y
    obtain ⟨S1, hS1, hP1⟩ := hτ.1 U (w + 1) (Sec.map ((mappingCone.fst u).1.v w (w + 1) rfl) y)
    obtain ⟨S2, hS2, hP2⟩ := hτ'.1 U w (Sec.map ((mappingCone.snd u).v w w (add_zero w)) y)
    refine ⟨S1 ⊓ S2, GrothendieckTopology.intersection_covering _ hS1 hS2, fun V g hg => ?_⟩
    obtain ⟨x1, hx1⟩ := hP1 V g hg.1
    obtain ⟨x2, hx2⟩ := hP2 V g hg.2
    refine ⟨Q1 f V w x1 + Q2 f V w x2, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, etale_mapping_cone_pairing_lift_comp_inl_incl, ← LinearMap.comp_apply ((σ τ τ' f u hc).lift V w), etale_mapping_cone_pairing_lift_comp_inr_incl,
      LinearMap.comp_apply, LinearMap.comp_apply, hx1, hx2, sm_res, sm_res]
    exact congrArg (fun φ => Sec.map φ (Sec.res g y)) (mappingCone.id_X u w (w + 1) rfl)
  · intro U w x hx
    have h1 : τ.lift U (w + 1) (P1 f U w x) = 0 := by
      rw [← LinearMap.comp_apply, etale_mapping_cone_pairing_fst_comp_lift τ τ' f u hc, LinearMap.comp_apply, hx, map_zero]
    have h2 : τ'.lift U w (P2 f U w x) = 0 := by
      rw [← LinearMap.comp_apply, etale_mapping_cone_pairing_snd_comp_lift τ τ' f u hc, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨S1, hS1, hP1⟩ := hτ.2 U (w + 1) _ h1
    obtain ⟨S2, hS2, hP2⟩ := hτ'.2 U w _ h2
    refine ⟨S1 ⊓ S2, GrothendieckTopology.intersection_covering _ hS1 hS2, fun V g hg => ?_⟩
    have e1 : Tens.res g (w + 1) (P1 f U w x) = 0 := hP1 V g hg.1
    have e2 : Tens.res g w (P2 f U w x) = 0 := hP2 V g hg.2
    rw [etale_mapping_cone_tensor_fst_proj_res_comm] at e1
    rw [etale_mapping_cone_tensor_snd_proj_res_comm] at e2
    show Tens.res g w x = 0
    rw [← LinearMap.id_apply (R := ULift.{1} R) (Tens.res g w x), ← decomp (J := J) f V w]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, e1, e2, map_zero, add_zero]
end LateralTheory.EtaleFoundations.conePf
