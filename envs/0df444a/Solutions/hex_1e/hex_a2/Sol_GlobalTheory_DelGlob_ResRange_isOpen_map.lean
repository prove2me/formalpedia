-- Prove2me | solution 1 for GlobalTheory.DelGlob.ResRange.isOpen_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:47.467522+00:00
-- url     : https://prove2.me/submissions/9c97ccf0-aaa0-48f8-912a-afb871ac11d0

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_02.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResGRangeSpec
import Theorems.hex_6e.hex_0c.Thm_GlobalTheory_DelGlob_ResRange_resG_apply
import Theorems.hex_21.hex_64.Thm_GlobalTheory_DelGlob_ResRange_mem_range_iff
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_34.hex_59.Thm_GlobalTheory_WeilRestrict_resG_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilRestrict.resG_apply



set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.ResRange
variable (Ω K L : Type) [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
attribute [local instance] embAction
namespace GlobalTheory.DelGlob.ResRange
theorem _root_.solution (N : Subgroup (G L Ω)) (hN : IsOpen (N : Set (G L Ω))) :
    IsOpen (N.map (resG K L Ω) : Set (G K Ω)) := by
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff L Ω (N : Set (G L Ω))).mp
    (hN.mem_nhds N.one_mem)
  have hfin : FiniteDimensional K ↥(E.restrictScalars K) :=
    (Module.Finite.trans (R := K) L ↥E : FiniteDimensional K ↥E)
  refine Subgroup.isOpen_mono (H₁ := (E.restrictScalars K).fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen _)
  intro σ hσ
  have hfix : ∀ z ∈ E, σ z = z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z hz
  obtain ⟨τ, hτ⟩ := (mem_range_iff Ω K L σ).2 (fun x => hfix _ (E.algebraMap_mem x))
  refine ⟨τ, hEN ?_, hτ⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  rw [← resG_apply Ω K L, hτ]
  exact hfix z hz
end GlobalTheory.DelGlob.ResRange
