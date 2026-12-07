-- Prove2me | solution 1 for GlobalTheory.ratFibre.isIntegral_of_flat_preimmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:46:40.80951+00:00
-- url     : https://prove2.me/submissions/b431d068-cd1b-43f5-a252-7362c7d3cb2a

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfDominantFlatCover
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurve
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.ratFibre
namespace GlobalTheory.ratFibre
theorem _root_.solution {X Y : Scheme.{0}} [IsIntegral X] [Nonempty Y] (j : Y ⟶ X)
    [Flat j] [IsPreimmersion j] : IsIntegral Y := by
  have hred (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    have h1 := Flat.stalkMap j y
    have h2 := j.stalkMap_surjective y
    algebraize [(j.stalkMap y).hom]
    have : IsLocalHom (algebraMap (X.presheaf.stalk (j y)) (Y.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (j.stalkMap y).hom)
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := X.presheaf.stalk (j y))
      (B := Y.presheaf.stalk y)
    exact isReduced_of_injective (RingEquiv.ofBijective (j.stalkMap y).hom
      ⟨FaithfulSMul.algebraMap_injective (X.presheaf.stalk (j y)) (Y.presheaf.stalk y), h2⟩).symm
      (RingEquiv.injective _)
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨η, -, hη⟩ := Flat.generalizingMap j (genericPoint_specializes (j y₀))
  have hg : IsGenericPoint η (Set.univ : Set Y) := by
    refine Set.eq_univ_of_forall fun y => specializes_iff_mem_closure.1 ?_
    rw [← j.isEmbedding.isInducing.specializes_iff, hη]
    exact genericPoint_specializes _
  have : IrreducibleSpace Y := (irreducibleSpace_def Y).2 hg.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced Y
end GlobalTheory.ratFibre
