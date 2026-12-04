-- Prove2me | solution 1 for GlobalTheory.SepCech.cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:00:42.117268+00:00
-- url     : https://prove2.me/submissions/ac559d0b-6ebe-4607-b47e-c9b6b62d0324

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_07.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingCocone
import Definitions.hex_29.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveCechDescentCohomologyStatement
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCohomologyContinuousOnConeOfLevelwiseStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitFiniteSubextensionRingCoconeStatement
import Definitions.hex_93.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLimitFiniteSubextensionSpecArrowConeStatement
import Definitions.hex_b5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechNerveLevelPreservesCofilteredLimitStatement
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuityCofilteredLimitRepresentedAffineStatement
import Definitions.hex_4a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecMapSmoothSurjectiveOfIsSeparableStatement
import Definitions.hex_42.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationSepClosureIsEquivalence
import Theorems.hex_5f.hex_f4.Thm_GlobalTheory_T_cechNerve_level_preserves_cofiltered_limit
import Theorems.hex_9c.hex_a3.Thm_GlobalTheory_T_continuity_cofiltered_limit_represented_affine
import Theorems.hex_8f.hex_ad.Thm_GlobalTheory_T_exists_representable_cech_level_of_stable
import Theorems.hex_85.hex_e3.Thm_GlobalTheory_T_isCohomologyContinuousOnCone_of_levelwise
import Theorems.hex_7e.hex_20.Thm_GlobalTheory_T_isColimit_finiteSubextensionRingCocone
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_T_isLimit_finiteSubextensionSpecArrowCone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.SepCech
namespace GlobalTheory.SepCech
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (hF : Finitary F) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] : ContCone R F (cechCone K Ω) := by
  obtain ⟨hc⟩ := GlobalTheory.T.isColimit_finiteSubextensionRingCocone K Ω
  obtain ⟨hl⟩ := GlobalTheory.T.isLimit_finiteSubextensionSpecArrowCone K Ω hc
  refine GlobalTheory.T.isCohomologyContinuousOnCone_of_levelwise R F _ _ _ (fun k => ?_)
  obtain ⟨hk⟩ := GlobalTheory.T.cechNerve_level_preserves_cofiltered_limit _ _ _ hl (fun _ _ _ => show IsIso (𝟙 _) from inferInstance)
    (fun _ => show IsIso (𝟙 _) from inferInstance) k
  refine GlobalTheory.T.continuity_cofiltered_limit_represented_affine R F hF _ _ _ hk (fun L => ?_) ?_
  · obtain ⟨Z, π, e, hπ, -⟩ := GlobalTheory.T.exists_representable_cech_level_of_stable @IsAffineHom _ _ (Spec.map (CommRingCat.ofHom (algebraMap K L.unop.1))) inferInstance k
    haveI := hπ
    exact ⟨Z, isAffine_of_isAffineHom π, ⟨e⟩⟩
  · obtain ⟨Z, π, e, -, -⟩ := GlobalTheory.T.exists_representable_cech_level_of_stable @IsAffineHom _ _ (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) inferInstance k
    exact ⟨Z, ⟨e⟩⟩
end GlobalTheory.SepCech
