-- Prove2me | solution 1 for GlobalTheory.EtC.TensUniv.lin_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:45.782481+00:00
-- url     : https://prove2.me/submissions/7b967a06-6b5e-46b0-bb83-97ecbfdb3d4a

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_EtC_TensUniv_tens_ind
import Theorems.hex_e7.hex_c3.Thm_GlobalTheory_EtC_TensUniv_lift_tof
import Theorems.hex_55.hex_1e.Thm_GlobalTheory_EtC_TensUniv_res_tof
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_EtC_TensUniv_res_map
import Theorems.hex_d3.hex_f5.Thm_GlobalTheory_EtC_TensUniv_tmap_tof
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
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TensUniv
theorem _root_.solution {I J I' J' K' : Cx R} (ν : Pair I' J' K') (f : I ⟶ I') (g : J ⟶ J') (w : ℤ) (V U : Scheme.{0})
    (k : V ⟶ U) (x : Tens I J U w) :
    Sec.res k ((ν.lift U w ∘ₗ tmap f g U w) x) = (ν.lift V w ∘ₗ tmap f g V w) (Tens.res k w x) := by
  induction x using tens_ind with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add]; exact congrArg₂ (· + ·) hx hy
  | ht p a b =>
    simp only [LinearMap.comp_apply, res_tof, tmap_tof, lift_tof]
    rw [ν.nat, res_map, res_map]
end GlobalTheory.EtC.TensUniv
