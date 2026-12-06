-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.exists_levRepInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:04:43.080138+00:00
-- url     : https://prove2.me/submissions/079af799-e67e-44ed-9bc2-86207fc0a4f0

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_15.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRapidSuperpositionCharacters
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCompactPartitionOnCompact
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_40.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOperatorGLnSmoothAffineTranslationSectionStatement
import Definitions.hex_dd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslateStatement
import Definitions.hex_33.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSumStatement
import Definitions.hex_88.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnipotentTimesGLrSetClosedSubgroupStatement
import Definitions.hex_e0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTruncatedRowUnipotentInvariantNonzeroStatement
import Definitions.hex_bd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSectionMatrixInvertibleLevelReductionStatement
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegrStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanMatrixSmoothingNeZeroAtOneStatement
import Definitions.hex_df.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovArchimedeanTotallyComplexMirabolic
import Theorems.hex_1f.hex_b2.Thm_GlobalTheory_JSW_MirCinf_levRepInf_zero
import Theorems.hex_9b.hex_9f.Thm_GlobalTheory_JSW_MirCinf_levRepInf_succ
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_90.hex_62.Thm_GlobalTheory_T_exists_archimedeanMatrixSmoothing_ne_zero_at_one
import Theorems.hex_fd.hex_97.Thm_GlobalTheory_T_isArchimedeanModerateGrowth_matrixSmoothingIntegral
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.JSW.MirCinf
theorem _root_.solution (r : ℕ) :
    r < n → ∀ W₀ : GL (Fin n) (Cinf E) → ℂ, IsModGrowthInf W₀ → W₀ 1 ≠ 0 → ∃ lam, lam W₀ ≠ 0 ∧ LevRepInf E n r lam := by
  induction r with
  | zero => exact fun _ W₀ _ h => ⟨_, h, levRepInf_zero n⟩
  | succ r ih =>
    intro hr W₀ hW h
    obtain ⟨α, hα, hαc, hαs, hα1⟩ := GlobalTheory.T.exists_archimedeanMatrixSmoothing_ne_zero_at_one E n W₀ hW.1 h
    obtain ⟨lam, h1, h2⟩ := ih (by omega) _ (GlobalTheory.T.isArchimedeanModerateGrowth_matrixSmoothingIntegral E n α hα.continuous hαc hαs W₀ hW) hα1
    exact ⟨_, h1, levRepInf_succ ⟨r, by omega⟩ hr h2 hα hαc hαs⟩
end GlobalTheory.JSW.MirCinf
