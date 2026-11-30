-- Prove2me | solution 1 for GlobalTheory.EtC.a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T01:46:42.454188+00:00
-- url     : https://prove2.me/submissions/ee961c11-b8bf-453c-9912-c35d45b54a7f

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_db.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpecStatement
import Definitions.hex_65.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearResolutionMapCohomologyEqZeroOfKillStatement
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionComparisonStatement
import Definitions.hex_b5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientRingInvariance
import Theorems.hex_d9.hex_09.Thm_GlobalTheory_EtC_SemiMap_sub_op
import Theorems.hex_8b.hex_5b.Thm_GlobalTheory_T_restrictScalarsResolutionMap_augmentation_spec
import Theorems.hex_15.hex_35.Thm_GlobalTheory_T_restrictScalars_resolution_comparison
import Theorems.hex_d1.hex_f6.Thm_GlobalTheory_T_semilinearResolutionMap_cohomology_eq_zero_of_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : A8 := by
  intro R S _ _ φ E F n
  obtain ⟨ρ₀, h₀, hb⟩ := GlobalTheory.T.restrictScalars_resolution_comparison R S φ F
  have hz := GlobalTheory.T.semilinearResolutionMap_cohomology_eq_zero_of_kill S R F ((restr φ).obj F) ((restrMap φ F).sub ρ₀) (fun U a => by
    change (restrMap φ F).app U 0 _ - ρ₀.app U 0 _ = 0
    rw [GlobalTheory.T.restrictScalarsResolutionMap_augmentation_spec R S φ F U a, h₀ U a, sub_self])
  have he : restrH φ E F n = ρ₀.op.app E n := by
    ext x
    have := hz E n x
    rw [SemiMap.sub_op] at this
    exact sub_eq_zero.mp this
  rw [he]
  exact hb E n
end GlobalTheory.EtC
