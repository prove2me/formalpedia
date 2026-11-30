-- Prove2me | solution 1 for LateralTheory.E.trunc0Pf.nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:49.083717+00:00
-- url     : https://prove2.me/submissions/2a79988d-451f-4a45-b3db-7c7fcd1b312b

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_ce.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_CochainComplexSingleFunctorZeroMapFZero
import Theorems.hex_f4.hex_98.Thm_LateralTheory_E_trunc0Pf_cochainComplex_singleFunctor_zero_map_f_zero
import Theorems.hex_bf.hex_56.Thm_LateralTheory_E_trunc0Pf_stupidTruncGEZeroIsoSingle_hom_f_zero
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
noncomputable section
open CategoryTheory Limits ZeroObject
open LateralTheory LateralTheory.E LateralTheory.E.trunc0Pf
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
namespace LateralTheory.E.trunc0Pf
theorem _root_.solution {K L : CochainComplex C ℤ} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (g : K ⟶ L) :
    HomologicalComplex.stupidTruncMap g (ComplexShape.embeddingUpIntGE 0) ≫ (eIso L).hom =
      (eIso K).hom ≫ (CochainComplex.singleFunctor C 0).map (g.f 0) := by
  ext i
  by_cases h : i = 0
  · subst h
    simp only [HomologicalComplex.comp_f, stupidTruncGEZeroIsoSingle_hom_f_zero, cochainComplex_singleFunctor_zero_map_f_zero, Category.assoc, Iso.inv_hom_id_assoc]
    erw [HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom_assoc]
    first
    | (apply Eq.symm; refine (Category.assoc _ _ _).trans ?_; congr 1; exact Iso.inv_hom_id_assoc _ _)
    | (dsimp only [CochainComplex.singleFunctor, CochainComplex.singleFunctors] at *; simp)
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 _ i h).eq_of_tgt _ _
end LateralTheory.E.trunc0Pf
