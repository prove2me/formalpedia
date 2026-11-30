-- Prove2me | solution 1 for GlobalTheory.EtC.TensQis.lift_tInr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:42.484414+00:00
-- url     : https://prove2.me/submissions/80a251f0-0801-4385-a4c9-8c277ca3c186

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplexStatement
import Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_EtC_TensQis_sm_mzero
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
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensQis
open scoped DirectSum TensorProduct
variable {R : Type} [CommRing R] {I I' J T T' : Cx R}
namespace GlobalTheory.EtC.TensQis
theorem _root_.solution (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T') (hc : τ.Compat τ' f (𝟙 J) u)
    (U : Scheme.{0}) (w : ℤ) (x : Tens I' J U w) :
    (conePair τ τ' f u hc).lift U w (tInr f U w x) = Sec.map ((mappingCone.inr u).f w) (τ'.lift U w x) := by
  have : (conePair τ τ' f u hc).lift U w ∘ₗ tInr f U w = (((mappingCone.inr u).f w).hom.app (op U)).hom ∘ₗ τ'.lift U w := by
    refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    simp only [LinearMap.comp_apply, tInr, Pair.lift, DirectSum.toModule_lof, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lift.tmul]
    change coneMul τ τ' f u U s t w hp (Sec.map ((mappingCone.inr f).f s) a) b =
      Sec.map ((mappingCone.inr u).f w) (τ'.mul U s t w hp a b)
    rw [coneMul_apply, fst_inr, map_zero, LinearMap.zero_apply, sm_mzero, zero_add, snd_inr]
  exact congrArg (fun k => k x) this
end GlobalTheory.EtC.TensQis
