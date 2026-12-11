-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CIFlatPf.ciFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T04:59:47.074205+00:00
-- url     : https://prove2.me/submissions/794da2b9-7ac8-4d56-bbea-ce9b12abf99a

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Theorems.hex_f2.hex_72.Thm_GlobalTheory_CompanionTheory_CIFlatPf_flat_localization
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_5c.hex_ca.Thm_GlobalTheory_IsQuasiRegularSeq_of_linearEquiv
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct RingTheory.Sequence
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CIFlatPf
namespace GlobalTheory.CompanionTheory.CIFlatPf
theorem _root_.solution : CompanionTheory.ObstructionTrivialLocus.CIFlat := by
  intro R C _ _ _ _ g _ f _
  have : Algebra.IsStandardSmooth R C := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth g
  have : Module.Flat R C := inferInstance
  refine Module.flat_of_isLocalized_maximal C (C ⧸ Ideal.span (Set.range f))
    (fun q _ => Localization.AtPrime q ⊗[C] (C ⧸ Ideal.span (Set.range f)))
    (fun q _ => TensorProduct.mk C _ _ 1) fun q _ => ?_
  have h := flat_localization R C g f q
  exact Module.Flat.of_linearEquiv
    (((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.AtPrime q)
      (Ideal.span (Set.range f))).restrictScalars R).toLinearEquiv.symm)
end GlobalTheory.CompanionTheory.CIFlatPf
