-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_lift_comp_inl_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:38.827181+00:00
-- url     : https://prove2.me/submissions/48de7bd1-dbc8-458f-a2ee-37f07553a356

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Theorems.hex_a8.hex_a6.Thm_LateralTheory_EtaleFoundations_conePf_sm_mzero
import Theorems.hex_23.hex_1f.Thm_LateralTheory_EtaleFoundations_conePf_shiftA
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
theorem _root_.solution (hc : τ.Compat τ' f (𝟙 J) u) (U : Scheme.{0}) (w : ℤ) :
    ((σ τ τ' f u hc).lift U w).comp (Q1 f U w) =
      (secL ((mappingCone.inl u).v (w + 1) w (by omega)) U).comp (τ.lift U (w + 1)) := by
  classical
  refine DirectSum.linearMap_ext _ fun q => TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, Q1, Pair.lift, DirectSum.toModule_lof, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.id_apply]
  show σmul τ τ' f u U (q.1.1 - 1) q.1.2 w (by have := q.2; omega)
      (Sec.map ((mappingCone.inl f).v q.1.1 (q.1.1 - 1) (by omega)) a) b =
    Sec.map ((mappingCone.inl u).v (w + 1) w (by omega)) (τ.mul U q.1.1 q.1.2 (w + 1) q.2 a b)
  rw [σmul_apply, shiftA τ f U q.1.1 q.1.2 w q.2 _ (by omega),
    ← sm_comp ((mappingCone.inl f).v _ _ _) ((mappingCone.snd f).v _ _ _), mappingCone.inl_v_snd_v, sm_zero, map_zero,
    LinearMap.zero_apply, sm_mzero, add_zero]
end LateralTheory.EtaleFoundations.conePf
