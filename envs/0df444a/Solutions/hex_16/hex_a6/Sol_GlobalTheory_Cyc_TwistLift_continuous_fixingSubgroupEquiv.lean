-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistLift.continuous_fixingSubgroupEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:06.108183+00:00
-- url     : https://prove2.me/submissions/14b86d3e-c6cf-4910-8ddd-daa90ccbefbe

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalExtCContinuous
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_f2.hex_7a.Thm_GlobalTheory_Cyc_mem_fixingSubgroup_adjoin_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TwistLift
theorem _root_.solution (L : IntermediateField ℚ_[l] (Om l)) :
    Continuous L.fixingSubgroupEquiv.symm ∧ Continuous L.fixingSubgroupEquiv := by
  have h1 : Continuous L.fixingSubgroupEquiv.symm := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (L.fixingSubgroup.subtype.comp L.fixingSubgroupEquiv.symm.toMonoidHom)
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
    obtain ⟨S, hS⟩ : E.FG := IntermediateField.essFiniteType_iff.1 inferInstance
    rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
    refine ⟨IntermediateField.adjoin L (S : Set (Om l)),
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
    intro g hg
    apply hEU
    rw [← hS, SetLike.mem_coe, mem_fixingSubgroup_adjoin_iff]
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x
      (IntermediateField.subset_adjoin _ _ hx)
  exact ⟨h1, (h1.homeoOfEquivCompactToT2 (f := L.fixingSubgroupEquiv.symm.toEquiv)).symm.continuous⟩
end GlobalTheory.Cyc.TwistLift
