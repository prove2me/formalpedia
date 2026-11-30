-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_example_lineQuotientDeterminant_hyps_ac3dcaf1999a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:26:57.247178+00:00
-- url     : https://prove2.me/submissions/c1e31151-4454-435c-ad2d-eda8033d4758

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Theorems.hex_3d.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_norm_single_zero_82ce3a20e3f4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 ∧
    Module.finrank ℂ (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 1 ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∧
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by
  have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_single_zero]; exact one_ne_zero
  exact ⟨finrank_euclideanSpace_fin, finrank_span_singleton hne,
    Submodule.mem_span_singleton_self _, hne⟩
end GroundTheory.Heights₂.Heights.FlagBundles
