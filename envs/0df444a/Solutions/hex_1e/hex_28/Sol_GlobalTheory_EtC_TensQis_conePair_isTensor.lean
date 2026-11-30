-- Prove2me | solution 1 for GlobalTheory.EtC.TensQis.conePair_isTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:07:02.303167+00:00
-- url     : https://prove2.me/submissions/29673035-7a3c-4f59-a241-c5d426ec48b2

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplexStatement
import Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
import Theorems.hex_3d.hex_75.Thm_GlobalTheory_EtC_TensQis_sm_mzero
import Theorems.hex_4d.hex_c4.Thm_GlobalTheory_EtC_TensQis_lift_tInl
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_EtC_TensQis_lift_tInr
import Theorems.hex_98.hex_66.Thm_GlobalTheory_EtC_TensQis_tDecomp
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_EtC_TensQis_res_tInl
import Theorems.hex_a0.hex_e1.Thm_GlobalTheory_EtC_TensQis_res_tInr
import Theorems.hex_4d.hex_a7.Thm_GlobalTheory_EtC_loc_and
import Theorems.hex_ce.hex_70.Thm_GlobalTheory_EtC_loc_calculus
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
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
    (hτ : τ.IsTensor) (hτ' : τ'.IsTensor) : (conePair τ τ' f u hc).IsTensor := by
  obtain ⟨-, loc_mono, loc_and, -, -, -, -⟩ := GlobalTheory.EtC.loc_calculus
  constructor
  · intro U w y
    have h1 := hτ.1 U (w + 1) (Sec.map ((mappingCone.fst u).1.v w (w + 1) rfl) y)
    have h2 := hτ'.1 U w (Sec.map ((mappingCone.snd u).v w w (add_zero w)) y)
    refine loc_mono _ _ _ (loc_and _ _ _ h1 h2) ?_
    rintro V g ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
    refine ⟨tInl f V w x1 + tInr f V w x2, ?_⟩
    rw [map_add, lift_tInl, lift_tInr, hx1, hx2, sm_res, sm_res, ← rs_madd, ← cone_eta]
  · intro U w x hx
    rw [← tDecomp f U w x, map_add, lift_tInl, lift_tInr] at hx
    have e1 : τ.lift U (w + 1) (tFst f U w x) = 0 := by
      have := congrArg (fun z => Sec.map ((mappingCone.fst u).1.v w (w + 1) rfl) z) hx
      simpa only [sm_madd, fst_inl, fst_inr, add_zero, sm_mzero] using this
    have e2 : τ'.lift U w (tSnd f U w x) = 0 := by
      have := congrArg (fun z => Sec.map ((mappingCone.snd u).v w w (add_zero w)) z) hx
      simpa only [sm_madd, snd_inl, snd_inr, zero_add, sm_mzero] using this
    refine loc_mono _ _ _ (loc_and _ _ _ (hτ.2 U (w + 1) _ e1) (hτ'.2 U w _ e2)) ?_
    rintro V g ⟨h1, h2⟩
    rw [← tDecomp f U w x, map_add, res_tInl, res_tInr, h1, h2, map_zero, map_zero, add_zero]
end GlobalTheory.EtC.TensQis
