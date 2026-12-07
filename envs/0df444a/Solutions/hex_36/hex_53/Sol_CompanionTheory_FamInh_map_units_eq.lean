-- Prove2me | solution 1 for CompanionTheory.FamInh.map_units_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:42.854086+00:00
-- url     : https://prove2.me/submissions/767efffd-f266-4b9d-993d-2b096171a515

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_9c.hex_87.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinA
import Definitions.hex_43.hex_4a.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinKer
import Definitions.hex_a5.hex_20.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_IsOpenQuotientMapArt0
import Theorems.hex_03.hex_7e.Thm_CompanionTheory_FamInh_isOpenQuotientMap_art0
import Theorems.hex_6f.hex_cf.Thm_CompanionTheory_FamInh_res_art0
import Theorems.hex_8c.hex_be.Thm_CompanionTheory_FamInh_eq_of_forall_res
import Theorems.hex_26.hex_ad.Thm_CompanionTheory_FamInh_isClosed_map_toAb
import Theorems.hex_dc.hex_09.Thm_CompanionTheory_FamInh_isAlgClosure_top
import Theorems.hex_2d.hex_06.Thm_CompanionTheory_FamInh_ine_le_ker_iff
import Theorems.hex_b1.hex_fe.Thm_CompanionTheory_FamInh_exists_place_between
import Theorems.hex_43.hex_dc.Thm_CompanionTheory_FamInh_inertia_eq_bot_iff
import Theorems.hex_20.hex_79.Thm_GroundTheory_Global_IdeleGroup_continuous_finiteEmbedding
import Theorems.hex_26.hex_27.Thm_GroundTheory_Global_mem_unitFiltrationUnits_zero_iff_valued
import Theorems.hex_52.hex_56.Thm_GroundTheory_Global_ramificationIdx_eq_one_of_units_le_ker_localSymbol
import Theorems.hex_04.hex_1f.Thm_GroundTheory_Global_units_le_ker_localSymbol
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_85.hex_35.Thm_GroundTheory_LocalField_isCompact_unitFiltrationUnits
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
open CompanionTheory CompanionTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
namespace CompanionTheory.FamInh
theorem _root_.solution (hA : IsPlaceOver A v) :
    (unitFiltrationUnits (v.adicCompletion E) 0).map ((art0 E Ω).comp (localIdele E v)) =
      (Ine (F := E) A).map (toAb E Ω) := by
  refine eq_of_forall_res ?_ (isClosed_map_toAb (isClosed_Ine A)) fun L _ _ => ?_
  · exact ((isCompact_unitFiltrationUnits 0).image ((isOpenQuotientMap_art0 E Ω).continuous.comp
      (IdeleGroup.continuous_finiteEmbedding v))).isClosed
  · have := isAlgClosure_top L
    obtain ⟨w, hw, hwv⟩ := exists_place_between (L := L) hA
    rw [ine_le_ker_iff L hw, inertia_eq_bot_iff v w]
    constructor
    · intro h
      refine ramificationIdx_eq_one_of_units_le_ker_localSymbol (v := v) (fun x hx => ?_) w
      rw [MonoidHom.mem_ker, ← res_art0]
      exact h ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, res_art0]
      refine units_le_ker_localSymbol L v ⟨w, hwv⟩ h ?_
      have h1 := mem_unitFiltrationUnits_zero_iff_valued.1 hx
      have h2 := mem_unitFiltrationUnits_zero_iff_valued.1 (Subgroup.inv_mem _ hx)
      exact (Submonoid.mem_units_iff _ _).2 ⟨h1.le, h2.le⟩
end CompanionTheory.FamInh
